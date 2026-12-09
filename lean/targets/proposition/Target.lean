import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Algebra.BigOperators.Fin
open scoped commutatorElement
open Multiplicative
open Finset

/- The presentation and fixed action are adapted from the TrureTuring definitions
   in D5/S3/Quantum/Algebra/GeneralizedCHSHGroupDecomposition.lean, lines 136–395.
   Revision 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5. -/

abbrev chshGD_P0 : FreeGroup (Fin 3) := FreeGroup.of 0
abbrev chshGD_P1 : FreeGroup (Fin 3) := FreeGroup.of 1
abbrev chshGD_J : FreeGroup (Fin 3) := FreeGroup.of 2
def chshGD_rels (n : ℕ) : Set (FreeGroup (Fin 3)) :=
  {chshGD_P0 ^ n, chshGD_P1 ^ n, chshGD_J ^ n, ⁅chshGD_J, chshGD_P0⁆, ⁅chshGD_J, chshGD_P1⁆} ∪
  {r | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n / 2 ∧
    r = chshGD_J ^ i * (chshGD_P0 ^ i * chshGD_P1 ^ (-(i : ℤ))) ^ 2}
abbrev chshGD_G (n : ℕ) := PresentedGroup (chshGD_rels n)
abbrev chshGD_L (n : ℕ) := Multiplicative (ZMod (2 * n)) ×
  (Fin (n - 2) → Multiplicative (ZMod 2))

noncomputable def chshGD_cyclicHom {H : Type*} [Group H] (n : ℕ) (a : H) (ha : a ^ n = 1) :
    Multiplicative (ZMod n) →* H :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift n
    ⟨zmultiplesHom (Additive H) (Additive.ofMul a), by
      change a ^ (n : ℤ) = 1
      simpa only [zpow_natCast] using ha⟩)

@[simp] theorem chshGD_cyclicHom_int {H : Type*} [Group H] (n : ℕ) (a : H) (ha)
    (i : ℤ) : chshGD_cyclicHom n a ha (ofAdd (i : ZMod n)) = a ^ i := by
  unfold chshGD_cyclicHom
  change Additive.toMul ((ZMod.lift n _) (i : ZMod n)) = _
  rw [ZMod.lift_coe]
  rfl
@[simp] private theorem chshGD_cyclicHom_one {H : Type*} [Group H] (n : ℕ) (a : H) (ha) :
    chshGD_cyclicHom n a ha (ofAdd (1 : ZMod n)) = a := by
  simpa using chshGD_cyclicHom_int n a ha 1

private theorem chshGD_cyclicHom_ext {H : Type*} [Group H] {n : ℕ}
    (f g : Multiplicative (ZMod n) →* H)
    (h : f (ofAdd (1 : ZMod n)) = g (ofAdd (1 : ZMod n))) : f = g := by
  apply (MonoidHom.eq_iff_eq_on_generator (g := ofAdd (1 : ZMod n))
    (fun x => by
      obtain ⟨i, hi⟩ := ZMod.intCast_surjective x.toAdd
      refine ⟨i, ?_⟩
      change ofAdd (i • (1 : ZMod n)) = x
      simpa using congrArg ofAdd hi) f g).mpr h

def chshGD_s (n : ℕ) : chshGD_L n := (ofAdd 1, 1)
def chshGD_t (n : ℕ) (i : Fin (n - 2)) : chshGD_L n := (1, Pi.mulSingle i (ofAdd 1))

@[simp] private theorem chshGD_s_order (n : ℕ) : chshGD_s n ^ (2*n) = 1 := by
  apply Prod.ext
  · change (2*n) • (1 : ZMod (2*n)) = 0
    simp
  · funext j
    simp [chshGD_s]
@[simp] private theorem chshGD_t_square (n : ℕ) (i : Fin (n-2)) : chshGD_t n i ^ 2 = 1 := by
  apply Prod.ext
  · simp [chshGD_t]
  · funext j
    by_cases h : j = i
    · subst j
      simp [chshGD_t, Pi.mulSingle_eq_same]
      rfl
    · simp [chshGD_t, Pi.mulSingle_eq_of_ne h]

noncomputable def chshGD_liftL {H : Type*} [Group H] (n : ℕ) (a : H)
    (b : Fin (n-2) → H) (ha : a ^ (2*n) = 1) (hb : ∀ i, b i ^ 2 = 1)
    (hc : ∀ i j, Commute (b i) (b j)) (hd : ∀ i, Commute a (b i)) : chshGD_L n →* H :=
  MonoidHom.noncommCoprod (chshGD_cyclicHom (2*n) a ha)
    (MonoidHom.noncommPiCoprod (fun i => chshGD_cyclicHom 2 (b i) (hb i)) (by
      intro i j hij x y
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
      obtain ⟨l, hl⟩ := ZMod.intCast_surjective y.toAdd
      have hx : x = ofAdd (k : ZMod 2) := congrArg ofAdd hk.symm
      have hy : y = ofAdd (l : ZMod 2) := congrArg ofAdd hl.symm
      simp only [hx, hy, chshGD_cyclicHom_int]
      exact (hc i j).zpow_zpow k l)) (by
      intro x y
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
      have hx : x = ofAdd (k : ZMod (2*n)) := congrArg ofAdd hk.symm
      rw [hx, chshGD_cyclicHom_int]
      simp only [MonoidHom.noncommPiCoprod, MonoidHom.coe_mk, OneHom.coe_mk]
      apply Finset.noncommProd_commute
      intro i hi
      obtain ⟨l, hl⟩ := ZMod.intCast_surjective (y i).toAdd
      have hy : y i = ofAdd (l : ZMod 2) := congrArg ofAdd hl.symm
      simp only [hy, chshGD_cyclicHom_int]
      exact (hd i).zpow_zpow k l)

@[simp] private theorem chshGD_liftL_s {H : Type*} [Group H] (n : ℕ) (a : H) (b) (ha hb hc hd) :
    chshGD_liftL n a b ha hb hc hd (chshGD_s n) = a := by
  simp [chshGD_liftL, chshGD_s]
@[simp] private theorem chshGD_liftL_t {H : Type*} [Group H] (n : ℕ) (a : H) (b) (ha hb hc hd)
    (i : Fin (n-2)) : chshGD_liftL n a b ha hb hc hd (chshGD_t n i) = b i := by
  simp only [chshGD_liftL, chshGD_t, MonoidHom.noncommCoprod_apply, map_one, one_mul]
  first
  | simpa only [MonoidHom.noncommPiCoprod_mulSingle, chshGD_cyclicHom_one]
  | erw [MonoidHom.noncommPiCoprod_mulSingle] <;>
      exact chshGD_cyclicHom_one 2 (b i) (hb i)

private theorem chshGD_L_hom_ext {H : Type*} [Group H] {n : ℕ} (f g : chshGD_L n →* H)
    (hs : f (chshGD_s n) = g (chshGD_s n)) (ht : ∀ i, f (chshGD_t n i) = g (chshGD_t n i)) : f = g := by
  have h1 : f.comp (MonoidHom.inl _ _) = g.comp (MonoidHom.inl _ _) :=
    chshGD_cyclicHom_ext _ _ hs
  have h2 : f.comp (MonoidHom.inr _ _) = g.comp (MonoidHom.inr _ _) := by
    apply MonoidHom.pi_ext
    intro i x
    have hh := congrArg (fun p : Multiplicative (ZMod 2) →* H => p x)
      (chshGD_cyclicHom_ext (f.comp ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ : Fin (n-2) => Multiplicative (ZMod 2)) i)))
        (g.comp ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ : Fin (n-2) => Multiplicative (ZMod 2)) i))) (ht i))
    exact hh
  apply DFunLike.ext
  intro x
  have hx : x = (x.1, 1) * (1, x.2) := by ext <;> simp
  rw [hx, map_mul, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun h1 x.1) (DFunLike.congr_fun h2 x.2)

def chshGD_ts (n : ℕ) : chshGD_L n := ∏ i, chshGD_t n i
@[simp] private theorem chshGD_ts_square (n : ℕ) : chshGD_ts n ^ 2 = 1 := by
  simp only [chshGD_ts, ← Finset.prod_pow, chshGD_t_square, Finset.prod_const_one]

def chshGD_u (n k : ℕ) : chshGD_L n :=
  if hk : 1 ≤ k ∧ k ≤ n - 2 then chshGD_t n ⟨k - 1, by omega⟩
  else if k = n - 1 then chshGD_s n ^ n * chshGD_ts n else 1

def chshGD_e (n k : ℕ) : chshGD_L n := chshGD_s n * chshGD_u n k

@[simp] private theorem chshGD_u_zero (n : ℕ) (hn : 2 ≤ n) : chshGD_u n 0 = 1 := by
  simp [chshGD_u, show 0 ≠ n-1 by omega]
@[simp] private theorem chshGD_u_end (n : ℕ) (hn : 2 ≤ n) : chshGD_u n n = 1 := by
  simp [chshGD_u, show ¬(1 ≤ n ∧ n ≤ n-2) by omega, show n ≠ n-1 by omega]
@[simp] private theorem chshGD_u_last (n : ℕ) (hn : 2 ≤ n) : chshGD_u n (n-1) = chshGD_s n ^ n * chshGD_ts n := by
  rw [chshGD_u, dif_neg (by omega), if_pos rfl]
@[simp] private theorem chshGD_u_basis (n : ℕ) (i : Fin (n-2)) : chshGD_u n (i.val+1) = chshGD_t n i := by
  simp [chshGD_u, show 1 ≤ i.val+1 ∧ i.val+1 ≤ n-2 by omega]
@[simp] private theorem chshGD_u_square (n k : ℕ) : chshGD_u n k ^ 2 = 1 := by
  unfold chshGD_u
  split
  · exact chshGD_t_square n _
  · split
    · rw [mul_pow, chshGD_ts_square, mul_one, ← pow_mul]
      simpa [Nat.mul_comm] using chshGD_s_order n
    · simp
@[simp] private theorem chshGD_e_square (n k : ℕ) : chshGD_e n k ^ 2 = chshGD_s n ^ 2 := by
  simp [chshGD_e, mul_pow]
@[simp] private theorem chshGD_e_order (n k : ℕ) : chshGD_e n k ^ (2*n) = 1 := by
  rw [pow_mul, chshGD_e_square, ← pow_mul, chshGD_s_order]

noncomputable def chshGD_step (n : ℕ) : chshGD_L n →* chshGD_L n :=
  chshGD_liftL n (chshGD_e n 1) (fun i => chshGD_e n (i.val+2) * (chshGD_e n 1)⁻¹)
    (chshGD_e_order n 1) (fun i => by simp [mul_pow, inv_pow])
    (fun _ _ => Commute.all _ _) (fun _ => Commute.all _ _)

@[simp] private theorem chshGD_step_s (n : ℕ) : chshGD_step n (chshGD_s n) = chshGD_e n 1 := chshGD_liftL_s ..
@[simp] private theorem chshGD_step_t (n : ℕ) (i : Fin (n-2)) :
    chshGD_step n (chshGD_t n i) = chshGD_e n (i.val+2) * (chshGD_e n 1)⁻¹ := chshGD_liftL_t ..
@[simp] private theorem chshGD_e_zero (n : ℕ) (hn : 2 ≤ n) : chshGD_e n 0 = chshGD_s n := by simp [chshGD_e, hn]
@[simp] private theorem chshGD_e_end (n : ℕ) (hn : 2 ≤ n) : chshGD_e n n = chshGD_s n := by simp [chshGD_e, hn]
@[simp] private theorem chshGD_step_e_basis (n : ℕ) (i : Fin (n-2)) :
    chshGD_step n (chshGD_e n (i.val+1)) = chshGD_e n (i.val+2) := by
  rw [chshGD_e, chshGD_u_basis, map_mul, chshGD_step_s, chshGD_step_t]
  simp

private theorem chshGD_ts_eq_range (n : ℕ) : chshGD_ts n = ∏ i ∈ range (n-2), chshGD_u n (i+1) := by
  rw [← Fin.prod_univ_eq_prod_range]
  simp [chshGD_ts]

private theorem chshGD_prod_e (n : ℕ) (hn : 2 ≤ n) :
    (∏ i ∈ range (n-1), chshGD_e n (i+1)) = (chshGD_s n)⁻¹ := by
  have har : n-1 = (n-2)+1 := by omega
  have hinit : (∏ i ∈ range (n-2), chshGD_e n (i+1)) = chshGD_s n ^ (n-2) * chshGD_ts n := by
    simp only [chshGD_e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [← chshGD_ts_eq_range]
  apply eq_inv_iff_mul_eq_one.mpr
  rw [har, Finset.prod_range_succ, hinit]
  rw [show n-2+1 = n-1 by omega, chshGD_e, chshGD_u_last n hn]
  calc
    chshGD_s n ^ (n-2) * chshGD_ts n * (chshGD_s n * (chshGD_s n ^ n * chshGD_ts n)) * chshGD_s n =
        chshGD_s n ^ ((n-2)+n+2) * chshGD_ts n ^ 2 := by
      simp only [pow_add, pow_two]; ac_rfl
    _ = 1 := by rw [show (n-2)+n+2 = 2*n by omega, chshGD_s_order, chshGD_ts_square, mul_one]

private theorem chshGD_step_e_last (n : ℕ) (hn : 2 ≤ n) : chshGD_step n (chshGD_e n (n-1)) = chshGD_s n := by
  have htail : chshGD_e n 1 * (∏ i ∈ range (n-2), chshGD_e n (i+2)) = (chshGD_s n)⁻¹ := by
    have h := chshGD_prod_e n hn
    rw [show n-1=(n-2)+1 by omega, Finset.prod_range_succ'] at h
    simpa [Nat.add_assoc, mul_comm] using h
  have hts : chshGD_step n (chshGD_ts n) =
      (∏ i ∈ range (n-2), chshGD_e n (i+2)) * ((chshGD_e n 1)⁻¹) ^ (n-2) := by
    rw [chshGD_ts_eq_range, map_prod]
    have hh : ∀ i ∈ range (n-2), chshGD_step n (chshGD_u n (i+1)) = chshGD_e n (i+2) * (chshGD_e n 1)⁻¹ := by
      intro i hi
      have hi' : i < n-2 := mem_range.mp hi
      rw [chshGD_u, dif_pos (by omega)]
      exact chshGD_step_t n ⟨i, hi'⟩
    rw [prod_congr rfl hh, Finset.prod_mul_distrib]
    simp
  rw [chshGD_e, chshGD_u_last n hn, map_mul, map_mul, map_pow, chshGD_step_s, hts]
  have hp : n = (n-2)+2 := by omega
  calc
    chshGD_e n 1 * (chshGD_e n 1 ^ n * ((∏ i ∈ range (n-2), chshGD_e n (i+2)) *
        (chshGD_e n 1)⁻¹ ^ (n-2))) = chshGD_e n 1 ^ 2 *
        (chshGD_e n 1 * (∏ i ∈ range (n-2), chshGD_e n (i+2))) := by
      have hpow : chshGD_e n 1 ^ n = chshGD_e n 1 ^ (n-2) * chshGD_e n 1 ^ 2 := by
        rw [← pow_add, ← hp]
      rw [hpow, inv_pow]
      simp only [pow_two]
      calc
        _ = (chshGD_e n 1 ^ (n-2) * (chshGD_e n 1 ^ (n-2))⁻¹) *
            (chshGD_e n 1 * chshGD_e n 1 * (chshGD_e n 1 * ∏ i ∈ range (n-2), chshGD_e n (i+2))) := by ac_rfl
        _ = _ := by rw [mul_inv_cancel, one_mul]
    _ = chshGD_s n := by rw [chshGD_e_square, htail]; group

private theorem chshGD_step_e (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k < n) :
    chshGD_step n (chshGD_e n k) = chshGD_e n (k+1) := by
  by_cases h0 : k = 0
  · subst k; simp [hn]
  by_cases hlast : k = n-1
  · subst k
    rw [chshGD_step_e_last n hn, show n-1+1=n by omega, chshGD_e_end n hn]
  have hi : k-1 < n-2 := by omega
  have h := chshGD_step_e_basis n ⟨k-1, hi⟩
  simpa only [show k-1+1=k by omega, show k-1+2=k+1 by omega] using h

private theorem chshGD_step_iter_s (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k ≤ n) :
    (chshGD_step n)^[k] (chshGD_s n) = chshGD_e n k := by
  induction k with
  | zero => simp [hn]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), chshGD_step_e n hn k (by omega)]

private theorem chshGD_step_period (n : ℕ) (hn : 2 ≤ n) : (chshGD_step n)^[n] = id := by
  have hs : (chshGD_step n)^[n] (chshGD_s n) = chshGD_s n := by rw [chshGD_step_iter_s n hn n le_rfl, chshGD_e_end n hn]
  let f : chshGD_L n →* chshGD_L n :=
    { toFun := (chshGD_step n)^[n], map_one' := iterate_map_one (chshGD_step n) n,
      map_mul' := iterate_map_mul (chshGD_step n) n }
  have hgen (k : ℕ) (hk : k ≤ n) : (chshGD_step n)^[n] (chshGD_e n k) = chshGD_e n k := by
    rw [← chshGD_step_iter_s n hn k hk, ← Function.iterate_add_apply, Nat.add_comm n k, Function.iterate_add_apply, hs]
  have ht (i : Fin (n-2)) : (chshGD_step n)^[n] (chshGD_t n i) = chshGD_t n i := by
    have hb : chshGD_t n i = chshGD_e n (i.val+1) * (chshGD_s n)⁻¹ := by simp [chshGD_e]
    rw [hb, iterate_map_mul, iterate_map_inv, hs, hgen (i.val+1) (by omega)]
  have hf : f = MonoidHom.id (chshGD_L n) := chshGD_L_hom_ext f _ hs ht
  exact congrArg (fun h : chshGD_L n →* chshGD_L n => (h : chshGD_L n → chshGD_L n)) hf

noncomputable def chshGD_stepAut (n : ℕ) (hn : 2 ≤ n) : MulAut (chshGD_L n) where
  toFun := chshGD_step n
  invFun := (chshGD_step n)^[n-1]
  left_inv x := by
    rw [← Function.iterate_succ_apply, show (n-1).succ=n by omega, chshGD_step_period n hn]
    rfl
  right_inv x := by
    rw [← Function.iterate_succ_apply' (chshGD_step n) (n-1) x, show (n-1).succ=n by omega, chshGD_step_period n hn]
    rfl
  map_mul' := map_mul (chshGD_step n)

private theorem chshGD_stepAut_period (n : ℕ) (hn : 2 ≤ n) : chshGD_stepAut n hn ^ n = 1 := by
  have hcoe (k : ℕ) : ⇑(chshGD_stepAut n hn ^ k) = (chshGD_step n)^[k] := by
    change ⇑(MulAut.toPerm (chshGD_L n) (chshGD_stepAut n hn ^ k)) = _
    rw [map_pow, Equiv.Perm.coe_pow]
    rfl
  apply DFunLike.ext
  intro x
  rw [hcoe, chshGD_step_period n hn]
  rfl

noncomputable def chshGD_alpha (n : ℕ) : Multiplicative (ZMod n) →* MulAut (chshGD_L n) :=
  if hn : 2 ≤ n then chshGD_cyclicHom n (chshGD_stepAut n hn) (chshGD_stepAut_period n hn) else 1

def wishpool_target_prop : Prop := ∀ n : ℕ, 2 ≤ n →
  Nonempty (chshGD_G n ≃* chshGD_L n ⋊[chshGD_alpha n] Multiplicative (ZMod n))
