import VerifiedTalmud.Catalog
/-! Shabbat 55a:13–16. Four proposals for when ancestral merit ceased. The time marker is the name in each clause, not a calendar date. -/
namespace Talmud.MeritPeriods
open Catalog

def hosea : List String := ["מימות", "הושע", "בן", "בארי"]
def hazael : List String := ["מימי", "חזאל"]
def elijah : List String := ["מימי", "אליהו"]
def hzPhrase : List String := ["מימי", "חזקיהו"]

def view (s : Person) (w : List String) :=
  s = «rav» ∧ w = hosea ∨ s = «shmuel-(amora)» ∧ w = hazael ∨
  s = «rabbi-yehoshua-b-levi» ∧ w = elijah ∨ s = «rabbi-yochanan-b-napacha» ∧ w = hzPhrase
theorem uniqueSpeaker (a b : Person) (w : List String) (h : view a w) (k : view b w) : a = b := by
  have d : hosea ≠ hazael ∧ hosea ≠ elijah ∧ hosea ≠ hzPhrase ∧
      hazael ≠ elijah ∧ hazael ≠ hzPhrase ∧ elijah ≠ hzPhrase := by decide
  unfold view at h k
  grind
theorem additionalName (p : Person) (w : List String) (h : view p w) :
    w.length > 2 ↔ p = «rav» := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
def kings (s k : Person) := s = «shmuel-(amora)» ∧ k = «chazael» ∨ s = «rabbi-yochanan-b-napacha» ∧ k = «hezekiah»
theorem royalDates (s k : Person) (h : kings s k) :
    (view s hazael ↔ k = «chazael») ∧ (view s hzPhrase ↔ k = «hezekiah») := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold view <;> decide

end Talmud.MeritPeriods
