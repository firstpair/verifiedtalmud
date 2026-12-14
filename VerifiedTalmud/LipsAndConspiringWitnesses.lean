import VerifiedTalmud.Catalog
/-! 4a:1–2. Blasphemy is different because it lies in the heart. Elsewhere moving the lips is an action. Their testimony depends on seeing, so their speech is not counted as an action. -/
namespace Talmud.LipsAndConspiringWitnesses
open Catalog

def paragraph1 : List String := ["שפתיו", "נהוי", "מעשה", "גבי", "מגדף", "אמר", "רבא", "שאני", "מגדף", "הואיל", "וישנו", "בלב", "אבל", "בעלמא", "עקימת", "שפתיו", "הוי", "מעשה"]
def paragraph2 : List String := ["מתיב", "רבי", "זירא", "יצאו", "עדים", "זוממין", "שאין", "בו", "מעשה", "ואמאי", "הא", "על", "פי", "כתיב", "בהן", "אמר", "רבא", "שאני", "עדים", "זוממין", "הואיל", "וישנן", "בראייה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev lipsAreAction (blasphemy : Bool) := !blasphemy
abbrev witnessAction (dependsOnSight : Bool) := !dependsOnSight

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 4 = ["אמר", "רבא", "שאני", "מגדף"]) else
  if p = «rav-zera» then decide ((words.drop 18).take 3 = ["מתיב", "רבי", "זירא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 14).take 4 = ["עקימת", "שפתיו", "הוי", "מעשה"]) ∧
    (lipsAreAction b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 21).take 6 = ["יצאו", "עדים", "זוממין", "שאין", "בו", "מעשה"]) ∧
    (witnessAction s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LipsAndConspiringWitnesses
