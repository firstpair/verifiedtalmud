import VerifiedTalmud.Catalog

namespace Talmud.AdultConsent
open Catalog
set_option autoImplicit false

/-! The issue is attribution of benefit under the vow, not
validity of a marriage or a general account of consent. -/
inductive Direction where | fatherToGroom | groomToFather
def objection (d : Direction) (adult consents : Prop) :=
  match d with
  | .fatherToGroom => ¬(adult ∧ consents)
  | .groomToFather => False

def survives (d : Direction) (adult consents : Prop) :=
  ¬objection d adult consents ∧ d ≠ .groomToFather

theorem resolution (d : Direction) (a c : Prop) :
    survives d a c ↔ d = .fatherToGroom ∧ a ∧ c := by
  cases d <;> simp [survives,objection]

theorem one_missing (a c : Prop) :
    (¬∃ d, survives d a c) ↔ ¬a ∨ ¬c := by
  simp [resolution]
  <;> grind

theorem reverse (a c : Prop) :
    ¬objection .groomToFather a c ∧ ¬survives .groomToFather a c := by
  simp [survives,objection]

inductive Step where | permission | challenge
def speaker : Step → Person
  | .permission => «rav-huna»
  | .challenge => «rav-zera»

/-- On which side of the initial tension does evidence fall,
once the baraita's adult-consent qualification is introduced? -/
def supported (s : Step) (a c : Prop) :=
  match s with
  | .permission => survives .fatherToGroom a c
  | .challenge => objection .fatherToGroom a c

theorem supporting_case (s : Step) :
    (∀ a c, supported s a c → c) ↔ speaker s = «rav-huna» := by
  cases s
  · exact iff_of_true (fun a c h => ((resolution _ _ _).mp h).2.2) rfl
  · exact iff_of_false (fun h => h True False (by simp [supported,objection])) (by decide)

theorem objecting_case (s : Step) :
    (∃ a c, supported s a c ∧ a ∧ ¬c) ↔ speaker s = «rav-zera» := by
  cases s
  · constructor
    · rintro ⟨a,c,k,_,nc⟩
      exact False.elim (nc (((resolution _ _ _).mp k).2.2))
    · exact fun h => False.elim ((by decide : «rav-huna» ≠ «rav-zera») h)
  · exact iff_of_true ⟨True,False,by simp [supported,objection],trivial,id⟩ rfl

end Talmud.AdultConsent
