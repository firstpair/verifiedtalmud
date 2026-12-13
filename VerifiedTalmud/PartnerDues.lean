import VerifiedTalmud.Catalog

namespace Talmud.PartnerDues
open Catalog
set_option autoImplicit false

/-! Chullin 136a:13–16. DISPUTE: competing accounts of
Rabbi Ilai's rule for joint ownership. MODELING: the force of the
verbal analogy is a premise, not a built-in rule of inference. -/
structure Dues where
  firstborn : Prop
  gifts : Prop
  teruma : Prop
  wool : Prop

def account (p : Person) (d : Dues) :=
  (p = «rava» ∧ d.firstborn ∧ d.gifts ∧ d.teruma ∧ ¬ d.wool) ∨
  (p = «rav-bivi-b-abaye» ∧ ¬ d.firstborn) ∨
  (p = «rav-hanina-from-sura» ∧ ¬ d.gifts)

theorem either_objection (p : Person)
    (h : p = «rav-bivi-b-abaye» ∨ p = «rav-hanina-from-sura») (d : Dues) :
    account p d → ¬ account «rava» d := by
  rcases h with rfl | rfl <;>
    simp [account,«rava»,«rav-bivi-b-abaye»,«rav-hanina-from-sura»] <;> grind

theorem independent :
    (∃ d, account «rav-bivi-b-abaye» d ∧ ¬ account «rav-hanina-from-sura» d) ∧
    (∃ d, account «rav-hanina-from-sura» d ∧ ¬ account «rav-bivi-b-abaye» d) := by
  exact ⟨⟨⟨False,True,True,False⟩, by simp [account,«rava»,«rav-bivi-b-abaye»,«rav-hanina-from-sura»]⟩,
    ⟨⟨True,False,False,False⟩, by simp [account,«rava»,«rav-bivi-b-abaye»,«rav-hanina-from-sura»]⟩⟩

theorem inferred_exemption (d : Dues) (h : account «rav-hanina-from-sura» d)
    (analogy : d.teruma → d.gifts) : ¬ d.teruma := by
  simp [account,«rava»,«rav-bivi-b-abaye»,«rav-hanina-from-sura»] at h
  exact fun t => h (analogy t)

theorem analogy_needed :
    ∃ d, account «rav-hanina-from-sura» d ∧ account «rav-bivi-b-abaye» d ∧
      (d.gifts ↔ d.wool) ∧ d.teruma := by
  exact ⟨⟨False,False,True,False⟩,Or.inr (Or.inr ⟨rfl,id⟩),
    Or.inr (Or.inl ⟨rfl,id⟩),Iff.rfl,trivial⟩

theorem joint_reconstruction (d : Dues) (common : ¬ d.wool) :
    (account «rav-bivi-b-abaye» d ∧ account «rav-hanina-from-sura» d ∧
      (d.teruma → d.gifts)) ↔
      ¬ (d.firstborn ∨ d.gifts ∨ d.teruma ∨ d.wool) := by
  simp [account,«rava»,«rav-bivi-b-abaye»,«rav-hanina-from-sura»,common]
  grind

/-! DISPUTE: Chullin 136a:23–25. A different question about
the same gift. Count distinct sheep in two years. The shared
animals, if any, count only once in the pooled model. Assume
sufficient fleece and no other disqualification. -/

def annual (a b : Nat) := 5 ≤ a ∨ 5 ≤ b
def pooled (a b overlap : Nat) := 5 ≤ a + b - overlap

theorem pooling_difference (a b overlap : Nat) (left : overlap ≤ a) (right : overlap ≤ b) :
    (¬ (annual a b ↔ pooled a b overlap)) ↔
      a < 5 ∧ b < 5 ∧ 5 + overlap ≤ a + b := by
  unfold annual pooled
  omega

theorem repeats_not_enough (a b : Nat) :
    pooled a b (min a b) ↔ annual a b := by
  unfold pooled annual
  omega

theorem two_not_decisive :
    ¬ ∃ infer : Prop → Prop,
      (infer (annual 2 2) ↔ annual 2 3) ∧
      (infer (pooled 2 2 2) ↔ pooled 2 3 0) := by
  rintro ⟨f,h,k⟩
  simp [annual,pooled] at h k
  exact h k

end Talmud.PartnerDues
