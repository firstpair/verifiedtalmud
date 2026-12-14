import VerifiedTalmud.Catalog
/-! 76b:14–15. The model keeps only the factor the Gemara treats as decisive, whether the victim could climb out. In the first clause he could not, and the one holding him down is liable although he did not push him. When the victim was able to come up. Shmuel derives liability for confining from the verse. -/
namespace Talmud.HoldingUnderWater
open Catalog

def paragraph14 : List String := ["וכבש", "עליו", "לתוך", "המים:", "רישא", "רבותא", "קמ\"ל", "וסיפא", "רבותא", "קמ\"ל", "רישא", "רבותא", "קמ\"ל", "אף", "על", "גב", "דלאו", "איהו", "דחפו", "כיון", "דאין", "יכול", "לעלות", "משם", "ומת", "חייב", "סיפא", "רבותא", "קמ\"ל", "אע\"ג", "דדחפו", "כיון", "דיכול", "לעלות", "משם", "ומת", "פטור"]
def paragraph15 : List String := ["כבש", "מנלן", "אמר", "שמואל", "דאמר", "קרא", "(במדבר", "לה,", "כא)", "או", "באיבה", "לרבות", "את", "המצמצם"]

def words : List String := paragraph14 ++ paragraph15
abbrev liableForDeath (ableToClimbOut : Bool) := !ableToClimbOut

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 40).take 1 = ["שמואל"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 13 = ["אף", "על", "גב", "דלאו", "איהו", "דחפו", "כיון", "דאין", "יכול", "לעלות", "משם", "ומת", "חייב"]) ∧
    (liableForDeath false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 31).take 6 = ["כיון", "דיכול", "לעלות", "משם", "ומת", "פטור"] ∧
     (words.drop 48).take 3 = ["לרבות", "את", "המצמצם"]) ∧
    (liableForDeath c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HoldingUnderWater
