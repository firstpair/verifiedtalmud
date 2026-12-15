import VerifiedTalmud.Catalog
/-! 19b:8–9. Restrict the anatomical universe to points below the knee and away from the ankle boundary. Use the initial explanation here. Treat the narrower scriptural reading as provisional in the ensuing discussion. -/
namespace Talmud.TheVowedLegAndTheAnkle
open Catalog

def paragraph8 : List String := ["ברגל", "עד", "הארכובה", "ורמינהו", "רגלים", "פרט", "לבעלי", "קבין"]
def paragraph9 : List String := ["בנדרים", "הלך", "אחר", "לשון", "בני", "אדם", "ודאורייתא", "פרט", "לבעלי", "קבין"]

def words : List String := paragraph8 ++ paragraph9
abbrev included (vow aboveAnkle : Bool) := vow || !aboveAnkle

theorem textualCase (a : Bool) :
    ((words.drop 0).take 3 = ["ברגל", "עד", "הארכובה"] ∧
     (words.drop 8).take 6 = ["בנדרים", "הלך", "אחר", "לשון", "בני", "אדם"]) ∧
    (included true a ≠ included false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 14).take 4 = ["ודאורייתא", "פרט", "לבעלי", "קבין"]) ∧
    (included true a = true ∧ included false a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheVowedLegAndTheAnkle
