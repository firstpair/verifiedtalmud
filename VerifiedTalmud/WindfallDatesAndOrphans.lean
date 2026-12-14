import VerifiedTalmud.Catalog
/-! 22b:8–9. The flag records that creeping things eat them. The flag records that the land is known to belong to orphans; without that it is not presumed. -/
namespace Talmud.WindfallDatesAndOrphans
open Catalog

def paragraph8 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "וכי", "מאחר", "דאיתותב", "רבא", "הני", "תמרי", "דזיקא", "היכי", "אכלינן", "להו", "אמר", "ליה", "כיון", "דאיכא", "שקצים", "ורמשים", "דקא", "אכלי", "להו", "מעיקרא", "יאושי", "מיאש", "מנייהו"]
def paragraph9 : List String := ["יתמי", "דלאו", "בני", "מחילה", "נינהו", "מאי", "אמר", "ליה", "באגא", "בארעא", "דיתמי", "לא", "מחזקינן"]

def words : List String := paragraph8 ++ paragraph9
abbrev despairsEarly (verminEatThem : Bool) := verminEatThem
abbrev mayEat (knownOrphansLand : Bool) := !knownOrphansLand

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 5).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 26).take 4 = ["מעיקרא", "יאושי", "מיאש", "מנייהו"]) ∧
    (despairsEarly v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 39).take 4 = ["בארעא", "דיתמי", "לא", "מחזקינן"]) ∧
    (mayEat k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.WindfallDatesAndOrphans
