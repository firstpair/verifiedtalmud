import VerifiedTalmud.Catalog
/-! 16a:14–15. Resh Lakish argues from a weaker ground of release to a stronger one. If the weaker suffices, the premise that release is monotone rules out exactly the case in which the stronger ground fails. Rabbi Hoshaya objects to the omission. If the ground applies but is omitted, the implication from applicability to listing is compatible with the omission exactly when completeness is dropped. -/
namespace Talmud.LakishAndTheOmittedGroundOfRelease
open Catalog

def paragraph14 : List String := ["יתירה", "עליו", "אמה", "העבריה:", "אמר", "ר\"ל", "אמה", "העבריה", "קונה", "את", "עצמה", "במיתת", "האב", "מרשות", "אדון", "מק\"ו", "ומה", "סימנין", "שאין", "מוציאין", "מרשות", "אב", "מוציאין", "מרשות", "אדון", "מיתה", "שמוציאה", "מרשות", "אב", "אינו", "דין", "שמוציאה", "מרשות", "אדון"]
def paragraph15 : List String := ["מיתיבי", "רב", "הושעיא", "יתירה", "עליו", "אמה", "העבריה", "שקונה", "את", "עצמה", "בסימנין", "ואם", "איתא", "ניתני", "נמי", "מיתת", "האב", "תנא", "ושייר"]

def words : List String := paragraph14 ++ paragraph15
def inference (strong weak monotone : Bool) := (!monotone || !weak || strong)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 1 = ["ר\"ל"]) else
  if p = «rav-hoshaya» then decide ((words.drop 35).take 2 = ["רב", "הושעיא"]) else
  false

theorem textualCase (x m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 16).take 9 = ["ומה", "סימנין", "שאין", "מוציאין", "מרשות", "אב", "מוציאין", "מרשות", "אדון"] ∧
     (words.drop 25).take 9 = ["מיתה", "שמוציאה", "מרשות", "אב", "אינו", "דין", "שמוציאה", "מרשות", "אדון"]) ∧
    (inference x true m = false ↔ x = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases m <;> decide

theorem consequence (complete : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 45).take 6 = ["ואם", "איתא", "ניתני", "נמי", "מיתת", "האב"] ∧
     (words.drop 51).take 2 = ["תנא", "ושייר"]) ∧
    (inference false true complete = true ↔ complete = false) := by
  refine ⟨by decide, ?_⟩
  cases complete <;> decide

end Talmud.LakishAndTheOmittedGroundOfRelease
