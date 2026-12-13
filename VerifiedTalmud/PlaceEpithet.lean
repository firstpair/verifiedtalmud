import VerifiedTalmud.Catalog

namespace Talmud.PlaceEpithet
open Catalog
set_option autoImplicit false

/- Two candidate grounds for the epithet, not an exhaustive
   classification of historical identities. -/
def compatible (named : Person) (origin residence : Prop) :=
  named = «uriah-the-hittite» ∧ (origin ∨ residence)

theorem ambiguity (r : Prop) :
    compatible «uriah-the-hittite» True r ∧
    compatible «uriah-the-hittite» False r ↔ r := by
  simp [compatible]

theorem exclusion_needed (r : Prop) :
    (∀ o : Prop, compatible «uriah-the-hittite» o r → o) ↔ ¬r := by
  constructor
  · exact fun h hr => h False ⟨rfl,.inr hr⟩
  · exact fun h _ e => e.2.resolve_right h

theorem roster (passes origin residence : Prop)
    (name : compatible «uriah-the-hittite» origin residence)
    (listed : passes) (challenge : origin → ¬passes) :
    residence ∧ ¬origin := by
  have no : ¬origin := fun h => challenge h listed
  exact ⟨name.2.resolve_left no,no⟩

end Talmud.PlaceEpithet
