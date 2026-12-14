import VerifiedTalmud.Catalog
/-! 12b:14–15. The flags mark a married woman and one doubtfully divorced. Rabbi Zeira reports the rule from Shmuel. The Sages gave it to him to prevent enmity. Where there is enmity anyway, the reason is gone. -/
namespace Talmud.FindOfDoubtfulDivorcee
open Catalog

def paragraph14 : List String := ["הכא", "במאי", "עסקינן", "במגורשת", "ואינה", "מגורשת", "דאמר", "רבי", "זירא", "אמר", "שמואל", "כל", "מקום", "שאמרו", "חכמים", "מגורשת", "ואינה", "מגורשת", "בעלה", "חייב", "במזונותיה"]
def paragraph15 : List String := ["טעמא", "מאי", "אמור", "רבנן", "מציאת", "אשה", "לבעלה", "כי", "היכי", "דלא", "תיהוי", "לה", "איבה", "הכא", "אית", "לה", "איבה", "ואיבה:"]

def words : List String := paragraph14 ++ paragraph15
abbrev supports (married doubtful : Bool) := married || doubtful
abbrev husbandsFind (harmonyToKeep : Bool) := harmonyToKeep

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 8).take 1 = ["זירא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["שמואל"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 6 = ["מגורשת", "ואינה", "מגורשת", "בעלה", "חייב", "במזונותיה"]) ∧
    (supports false true = true ∧ supports false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 6 = ["כי", "היכי", "דלא", "תיהוי", "לה", "איבה"]) ∧
    (husbandsFind p = false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FindOfDoubtfulDivorcee
