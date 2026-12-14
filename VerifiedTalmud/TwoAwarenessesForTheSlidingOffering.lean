import VerifiedTalmud.Catalog
/-! 5a:6–7. From the doubled “and it was concealed”: one is liable only with awareness before and after a lapse. The flags are awareness at the start and at the end. “And it was concealed” implies he once knew, and “and he knew” is the later awareness: two awarenesses from single words. -/
namespace Talmud.TwoAwarenessesForTheSlidingOffering
open Catalog

def paragraph6 : List String := ["גופא", "מנין", "שאינו", "חייב", "אלא", "על", "שיש", "בה", "ידיעה", "בתחלה", "וידיעה", "בסוף", "והעלם", "בינתים", "ת\"ל", "(ויקרא", "ה,", "ב)", "ונעלם", "ונעלם", "שני", "פעמים", "דברי", "ר\"ע"]
def paragraph7 : List String := ["רבי", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "ונעלם", "מכלל", "שידע", "והוא", "ידע", "הרי", "כאן", "שתי", "ידיעות", "א\"כ", "מה", "ת\"ל", "ונעלם", "לחייב", "על", "העלם", "טומאה", "ועל", "העלם", "מקדש:"]

def words : List String := paragraph6 ++ paragraph7
abbrev liable (awareBefore awareAfter : Bool) := awareBefore && awareAfter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 22).take 2 = ["דברי", "ר\"ע"]) else
  if p = «rabi» then decide ((words.drop 24).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 18).take 6 = ["ונעלם", "ונעלם", "שני", "פעמים", "דברי", "ר\"ע"]) ∧
    (liable a false = false ∧ liable true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 28).take 12 = ["הרי", "הוא", "אומר", "ונעלם", "מכלל", "שידע", "והוא", "ידע", "הרי", "כאן", "שתי", "ידיעות"]) ∧
    (liable true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoAwarenessesForTheSlidingOffering
