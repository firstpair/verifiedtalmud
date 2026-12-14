import VerifiedTalmud.Catalog
/-! 39a:7–8. The first flag records that the flame was carried on a chip of wood, Rav Sheshet’s reading of the second baraita. The second flag records a chip large enough to cook an easily cooked egg, which would be liable by itself. -/
namespace Talmud.FlameOnAChip
open Catalog

def paragraph7 : List String := ["המוציא", "גחלת", "לרשות", "הרבים", "חייב", "ושלהבת", "פטור:", "והא", "תניא", "המוציא", "שלהבת", "כל", "שהוא", "חייב", "אמר", "רב", "ששת", "כגון", "שהוציאו", "בקיסם"]
def paragraph8 : List String := ["ותיפוק", "ליה", "משום", "קיסם", "בדלית", "ליה", "שעורא", "דתנן", "המוציא", "עצים", "כדי", "לבשל", "ביצה", "קלה"]

def words : List String := paragraph7 ++ paragraph8
abbrev liableForFlame (onChip chipHasMeasure : Bool) := onChip && !chipHasMeasure

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 15).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 7 = ["המוציא", "גחלת", "לרשות", "הרבים", "חייב", "ושלהבת", "פטור:"]) ∧
    (liableForFlame false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c m : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 20).take 7 = ["ותיפוק", "ליה", "משום", "קיסם", "בדלית", "ליה", "שעורא"]) ∧
    (liableForFlame c m = true ↔ c = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.FlameOnAChip
