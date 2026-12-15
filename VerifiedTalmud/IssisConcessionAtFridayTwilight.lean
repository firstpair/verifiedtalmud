import VerifiedTalmud.Catalog
/-! 32a:20–22. Assume at least one runner. The contrast is between two runners and a runner meeting a walker. The permission to run changes only the mixed case. Hanina is introduced here and his words follow on 32b. -/
namespace Talmud.IssisConcessionAtFridayTwilight
open Catalog

def paragraph20 : List String := ["ממאי", "מדקתני", "או", "שהיו", "שניהם", "רצין", "פטורין", "הא", "תו", "ל\"ל", "השתא", "אחד", "רץ", "ואחד", "מהלך", "פטור", "שניהם", "רצין", "מבעיא", "אלא", "הכי", "קאמר", "אחד", "רץ", "ואחד", "מהלך", "פטור", "בד\"א", "בע\"ש", "בין", "השמשות", "אבל", "בחול", "אחד", "רץ", "ואחד", "מהלך", "חייב", "שניהם", "רצין", "אפי'", "בחול", "פטורין"]
def paragraph21 : List String := ["אמר", "מר", "ומודה", "איסי", "בע\"ש", "בין", "השמשות", "שהוא", "פטור", "מפני", "שרץ", "ברשות", "בע\"ש", "מאי", "ברשות", "איכא"]
def paragraph22 : List String := ["כדר'", "חנינא", "דאמר", "ר'", "חנינא"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev teachers := [«issi-b-yehudah»,«rabbi-chanina-b-chama»]
abbrev exempt (both twilight : Bool) := both || twilight

def inPassage (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((words.drop 46).take 1 = ["איסי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 62).take 2 = ["ר'", "חנינא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 31).take 12 = ["אבל", "בחול", "אחד", "רץ", "ואחד", "מהלך", "חייב", "שניהם", "רצין", "אפי'", "בחול", "פטורין"]) ∧
    (exempt b false = false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 45).take 7 = ["ומודה", "איסי", "בע\"ש", "בין", "השמשות", "שהוא", "פטור"] ∧
     (words.drop 59).take 2 = ["כדר'", "חנינא"]) ∧
    (teachers.Nodup ∧ (exempt b true ≠ exempt b false ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.IssisConcessionAtFridayTwilight
