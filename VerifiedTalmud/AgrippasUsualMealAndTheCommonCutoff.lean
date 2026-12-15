import VerifiedTalmud.Catalog
/-! 107b:2–4. Express the rejected personal adjustment as a five-hour shift, using the two ordinal labels. Use an inclusive cutoff on hour labels. The teaching rejects a personal exception. This comparison does not fix an exact minute. -/
namespace Talmud.AgrippasUsualMealAndTheCommonCutoff
open Catalog

def paragraph2 : List String := ["אמר", "רבינא", "ת\"ש", "אפילו", "אגריפס", "המלך", "שהוא", "רגיל", "לאכול", "בתשע", "שעות", "אותו", "היום", "לא", "יאכל", "עד", "שתחשך", "אי", "אמרת", "בשלמא", "סמוך", "למנחה", "קטנה", "תנן", "היינו", "רבותיה", "דאגריפס"]
def paragraph3 : List String := ["אלא", "אי", "אמרת", "סמוך", "למנחה", "גדולה", "תנן", "מאי", "רבותיה", "דאגריפס", "חל", "איסור", "עליה", "מעיקרא", "אלא", "סמוך", "למנחה", "קטנה", "תנן"]
def paragraph4 : List String := ["סוף", "סוף", "מאי", "רבותיה", "דאגריפס", "הא", "מטיא", "ליה", "זמן", "איסורא", "מהו", "דתימא", "תשע", "שעות", "לאגריפס", "כארבע", "שעות", "דידן", "דמי", "קמ\"ל"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev translatedHour (personal : Bool) (h : Nat) := if personal then h - 5 else h

def inPassage (p : Person) : Bool :=
  if p = «agrippa» then decide ((words.drop 4).take 2 = ["אגריפס", "המלך"]) else
  false

theorem textualCase  :
    (inPassage «agrippa» = true ∧
     (words.drop 3).take 8 = ["אפילו", "אגריפס", "המלך", "שהוא", "רגיל", "לאכול", "בתשע", "שעות"] ∧
     (words.drop 58).take 7 = ["תשע", "שעות", "לאגריפס", "כארבע", "שעות", "דידן", "דמי"]) ∧
    (translatedHour true 9 = 4 ∧ translatedHour false 9 = 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Nat) :
    (inPassage «agrippa» = true ∧
     (words.drop 11).take 6 = ["אותו", "היום", "לא", "יאכל", "עד", "שתחשך"] ∧
     (words.drop 58).take 8 = ["תשע", "שעות", "לאגריפס", "כארבע", "שעות", "דידן", "דמי", "קמ\"ל"]) ∧
    ((translatedHour true 9 < c ∧ c ≤ translatedHour false 9) ↔ 4 < c ∧ c ≤ 9) := by
  refine ⟨by decide, ?_⟩
  simp [translatedHour]

end Talmud.AgrippasUsualMealAndTheCommonCutoff
