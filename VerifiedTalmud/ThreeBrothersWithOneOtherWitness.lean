import VerifiedTalmud.Catalog
/-! 56b:9. One brother in each year is paired with the same unrelated witness. Compare Rabbi Yosei’s two versions of the meeting of Abba Ḥalafta and Yoḥanan ben Nuri, both reporting Akiva’s objection to partial evidence. Model the special penalty for conspiring witnesses in the complete three-year claim. Each input means the corresponding annual pair was exposed in the required manner. -/
namespace Talmud.ThreeBrothersWithOneOtherWitness
open Catalog

def words : List String := ["שלשה", "אחין", "ואחד", "מצטרף", "עמהן", "הרי", "אלו", "שלש", "עדיות", "והן", "עדות", "אחת", "להזמה:"]
def context56bp3 : List String := ["גמ׳", "מתניתין", "דלא", "כרבי", "עקיבא", "דתניא", "א\"ר", "יוסי", "כשהלך", "אבא", "חלפתא", "אצל", "רבי", "יוחנן", "בן", "נורי", "ללמוד", "תורה", "ואמרי", "לה", "ר'", "יוחנן", "בן", "נורי", "אצל", "אבא", "חלפתא", "ללמוד", "תורה", "אמר", "לו", "הרי", "שאכלה", "שנה", "ראשונה", "בפני", "שנים", "שניה", "בפני", "שנים", "שלישית", "בפני", "שנים", "מהו", "אמר", "לו", "הרי", "זו", "חזקה"]
def context56bp4 : List String := ["אמר", "לו", "אף", "אני", "אומר", "כן", "אלא", "שר\"ע", "חולק", "בדבר", "זה", "שהיה", "ר\"ע", "אומר", "(דברים", "יט,", "טו)", "דבר", "ולא", "חצי", "דבר"]


def brothersInYear (a b c : Nat) := a + b + c
def unified (one two three : Bool) := one && two && three

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context56bp3.drop 6).take 2 = ["א\"ר", "יוסי"]) else
  if p = «abba-halafta» then decide ((context56bp3.drop 9).take 2 = ["אבא", "חלפתא"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((context56bp3.drop 12).take 4 = ["רבי", "יוחנן", "בן", "נורי"]) else
  if p = «rabbi-akiva» then decide ((context56bp4.drop 7).take 4 = ["שר\"ע", "חולק", "בדבר", "זה"]) else
  false

theorem annualPairs (a b c : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abba-halafta» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 9 = ["שלשה", "אחין", "ואחד", "מצטרף", "עמהן", "הרי", "אלו", "שלש", "עדיות"]) ∧
    (a = 1 → b = 1 → c = 1 → brothersInYear a b c + 3 = 6 ∧ a+1 = 2 ∧ b+1 = 2 ∧ c+1 = 2) := by
  refine ⟨by decide, ?_⟩
  unfold brothersInYear
  omega

theorem conspiracy (a b c : Bool) :
    ((words.drop 9).take 4 = ["והן", "עדות", "אחת", "להזמה:"]) ∧
    ((unified a b c = true ↔ a = true ∧ b = true ∧ c = true) ∧ unified true true false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.ThreeBrothersWithOneOtherWitness
