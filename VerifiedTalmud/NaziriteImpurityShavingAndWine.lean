import VerifiedTalmud.Catalog
/-! 44a:5–6. Impurity undoes all the days counted and requires an offering; shaving undoes only thirty days, and wine undoes none. Impurity and shaving are permitted for a mitzva, for an unattended corpse and a leper’s shaving, but wine never is. The flag marks shaving: when only twenty days were counted, shaving undoes those twenty. -/
namespace Talmud.NaziriteImpurityShavingAndWine
open Catalog

def paragraph5 : List String := ["חומר", "ביוצא", "מן", "הגפן", "מבטומאה", "ובתגלחת", "שהיוצא", "מן", "הגפן", "לא", "הותר", "מכללו", "וטומאה", "ותגלחת", "הותרו", "מכללן", "בתגלחת", "מצוה", "ובמת", "מצוה"]
def paragraph6 : List String := ["וחומר", "בטומאה", "מבתגלחת", "שהטומאה", "סותרת", "את", "הכל", "וחייבין", "עליה", "קרבן", "ותגלחת", "אינה", "סותרת", "אלא", "שלשים", "ואין", "חייבין", "עליה", "קרבן:"]

def words : List String := paragraph5 ++ paragraph6
abbrev daysUndone (counted : Nat) (impure shaved : Bool) : Nat := if impure then counted else if shaved then min counted 30 else 0

theorem textualCase  :
    ((words.drop 30).take 5 = ["ותגלחת", "אינה", "סותרת", "אלא", "שלשים"]) ∧
    (daysUndone 50 true false = 50 ∧ daysUndone 50 false true = 30 ∧ daysUndone 50 false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 12).take 4 = ["וטומאה", "ותגלחת", "הותרו", "מכללן"]) ∧
    (daysUndone 20 false s = (if s then 20 else 0)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NaziriteImpurityShavingAndWine
