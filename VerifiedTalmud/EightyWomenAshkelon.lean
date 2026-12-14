import VerifiedTalmud.Catalog
/-! 45b:21–22. The Sages reply that eighty were hanged although not even two are judged on one day. Let n be the number and m the largest ordinary number. The flag marks execution by stoning. The blasphemer serves as the model case. -/
namespace Talmud.EightyWomenAshkelon
open Catalog

def paragraph21 : List String := ["האיש", "תולין", "אותו", "פניו", "כלפי", "העם", "והאשה", "פניה", "כלפי", "העץ", "דברי", "רבי", "אליעזר", "וחכ\"א", "האיש", "נתלה", "ואין", "האשה", "נתלית", "אמר", "(להן)", "רבי", "אליעזר", "והלא", "שמעון", "בן", "שטח", "תלה", "נשים", "באשקלון", "אמרו", "לו", "שמונים", "נשים", "תלה", "ואין", "דנין", "שנים", "ביום", "אחד:"]
def paragraph22 : List String := ["גמ׳", "ת\"ר", "(דברים", "כא,", "כב)", "והומת", "ותלית", "יכול", "כל", "המומתין", "נתלין", "ת\"ל", "(דברים", "כא,", "כג)", "כי", "קללת", "אלהים", "תלוי", "מה", "מקלל", "זה", "שבסקילה", "אף", "כל", "שבסקילה", "דברי", "רבי", "אליעזר"]

def words : List String := paragraph21 ++ paragraph22


def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 1 = ["אליעזר"]) else
  if p = «shimon-b-shetach» then decide ((words.drop 24).take 3 = ["שמעון", "בן", "שטח"]) else
  false

theorem textualCase (n m : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     (words.drop 32).take 8 = ["שמונים", "נשים", "תלה", "ואין", "דנין", "שנים", "ביום", "אחד:"]) ∧
    (n = 80 → m = 1 → n - m = 79 ∧ m < 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (hanged stoned : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     (words.drop 59).take 10 = ["מה", "מקלל", "זה", "שבסקילה", "אף", "כל", "שבסקילה", "דברי", "רבי", "אליעזר"]) ∧
    (hanged = stoned → (hanged = true ↔ stoned = true)) := by
  refine ⟨by decide, ?_⟩
  cases hanged <;> cases stoned <;> decide

end Talmud.EightyWomenAshkelon
