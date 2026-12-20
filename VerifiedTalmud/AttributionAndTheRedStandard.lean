import VerifiedTalmud.Catalog
/-! 19b:21. Use the two reported attributions, to salve by Rabbi Meir and sap by Rabbi Yehuda HaNasi, as potential objections. Assume an alternative attribution matters for this particular comparison only if it concerns the red under discussion. Compare the proposal that the incidents concern other colors with taking both as red. Retain both attributions as given and vary only the classification. -/
namespace Talmud.AttributionAndTheRedStandard
open Catalog

def words : List String := ["ר\"נ", "אמר", "כדם", "הקזה", "מיתיבי", "מעשה", "ותלה", "ר\"מ"]
def context20ap1 : List String := ["בקילור", "ורבי", "תלה", "בשרף", "שקמה", "מאי", "לאו", "אאדום"]
def context20ap2 : List String := ["לא", "אשאר", "דמים"]


def testsRed (red competingSource : Bool) := red && competingSource

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 2 = ["ר\"נ", "אמר"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["ר\"מ"]) else
  if p = «rabi» then decide ((context20ap1.drop 1).take 2 = ["ורבי", "תלה"]) else
  false

theorem challenge (r s t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-meir» = true ∧
     (context20ap1.drop 0).take 5 = ["בקילור", "ורבי", "תלה", "בשרף", "שקמה"] ∧
     (context20ap2.drop 0).take 3 = ["לא", "אשאר", "דמים"] ∧
     (words.drop 2).take 2 = ["כדם", "הקזה"] ∧
     (words.drop 4).take 4 = ["מיתיבי", "מעשה", "ותלה", "ר\"מ"]) ∧
    ((testsRed r s || testsRed r t) = true ↔ r = true ∧ (s = true ∨ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> cases t <;> decide

theorem otherColors (s t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabi» = true ∧
     (context20ap2.drop 0).take 3 = ["לא", "אשאר", "דמים"] ∧
     (words.drop 4).take 4 = ["מיתיבי", "מעשה", "ותלה", "ר\"מ"]) ∧
    (testsRed false s = testsRed false t ∧ testsRed true s = s ∧ testsRed true t = t) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.AttributionAndTheRedStandard
