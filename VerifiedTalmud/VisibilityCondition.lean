import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 7:7:5. Ammi bar Uqba transmits Yose ben Hanina's facial qualification. The passage answers a visibility objection with the head covering.
MODEL: Historical text categories only. Distinguish classification from ability to raise this particular claim.
-/
namespace Talmud.VisibilityCondition
open Catalog

def counted (report : Person) (face large hair : Prop) :=
  report = «rebbi-ammi-b-uqba» ∧ (face ∨ large ∨ hair)

def claim (report : Person) (face large hair hidden : Prop) :=
  counted report face large hair ∧ hidden

theorem distinction (f l h x : Prop) :
    (counted «rebbi-ammi-b-uqba» f l h ∧ ¬ claim «rebbi-ammi-b-uqba» f l h x) ↔
      (f ∨ l ∨ h) ∧ ¬ x := by
  simp [claim,counted]; grind

theorem location (l h x : Prop) :
    (claim «rebbi-ammi-b-uqba» True l h x ∧ ¬ claim «rebbi-ammi-b-uqba» False l h x)
      ↔ x ∧ ¬ l ∧ ¬ h := by
  simp [claim,counted]; grind

theorem counterexample :
    ¬ ∀ x, counted «rebbi-ammi-b-uqba» True False False →
      ¬ claim «rebbi-ammi-b-uqba» True False False x := by
  intro h
  exact h True (by simp [counted]) (by simp [claim,counted])

end Talmud.VisibilityCondition
