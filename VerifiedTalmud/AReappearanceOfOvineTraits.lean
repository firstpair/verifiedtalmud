import VerifiedTalmud.Catalog
/-! 17a:11. The offspring resembles its maternal grandmother alone. Model restoration as the disputed sufficiency of that resemblance for this firstborn rule. Assume a direct maternal match already suffices and isolate the effect of the additional generation. -/
namespace Talmud.AReappearanceOfOvineTraits
open Catalog

def words : List String := ["ואיבעית", "אימא", "ברחל", "בת", "עז", "בת", "רחל", "מר", "סבר", "חזרה", "שייות", "למקומן", "ומר", "סבר", "לא", "חזרה", "שייות", "למקומן"]

abbrev included77 (restoration matchesMother matchesGrandmother : Bool) := matchesMother || (restoration && matchesGrandmother)

theorem textualCase (r : Bool) :
    ((words.drop 2).take 5 = ["ברחל", "בת", "עז", "בת", "רחל"] ∧
     (words.drop 7).take 11 = ["מר", "סבר", "חזרה", "שייות", "למקומן", "ומר", "סבר", "לא", "חזרה", "שייות", "למקומן"]) ∧
    (included77 r false true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (m g : Bool) :
    ((words.drop 9).take 3 = ["חזרה", "שייות", "למקומן"] ∧
     (words.drop 14).take 4 = ["לא", "חזרה", "שייות", "למקומן"]) ∧
    ((included77 true m g ≠ included77 false m g) ↔ m = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases g <;> decide

end Talmud.AReappearanceOfOvineTraits
