import VerifiedTalmud.Catalog
/-! 30b:3–4. The first flag marks dripping water, the second that drop follows drop without a pause, as Rav Ashi requires. Rav Menashei, who speaks about the dip, has no catalog entry. The first flag marks grapes or figs, the second eating at night. He eats without concern even at night, which supports Shmuel’s ruling about the mouth of a fig. -/
namespace Talmud.DripAfterDrip
open Catalog

def paragraph3 : List String := ["כותח", "הבבלי", "אין", "בו", "משום", "גילוי", "ובני", "גולה", "נהגו", "בו", "איסור", "אמר", "רב", "מנשי", "אי", "אית", "ביה", "נקורי", "חיישינן", "אמר", "רב", "חייא", "בר", "אשי", "אמר", "שמואל", "מי", "טיף", "טיף", "אין", "בו", "משום", "גילוי", "אמר", "רב", "אשי", "והוא", "דעביד", "טיף", "להדי", "טיף", "טיף"]
def paragraph4 : List String := ["אמר", "רב", "חייא", "בר", "אשי", "אמר", "שמואל", "פי", "תאנה", "אין", "בו", "משום", "גילוי", "כמאן", "כי", "האי", "תנא", "דתניא", "רבי", "אליעזר", "אומר", "אוכל", "אדם", "ענבים", "ותאנים", "בלילה", "ואינו", "חושש", "משום", "שנאמר", "(תהלים", "קטז,", "ו)", "שומר", "פתאים", "ה'"]

def words : List String := paragraph3 ++ paragraph4
abbrev dripExempt (dripping continuous : Bool) := dripping && continuous
abbrev mustWorry (figOrGrape atNight : Bool) := !figOrGrape

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 20).take 6 = ["רב", "חייא", "בר", "אשי", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 3 = ["אמר", "שמואל", "מי"]) else
  if p = «rav-ashi» then decide ((words.drop 33).take 4 = ["אמר", "רב", "אשי", "והוא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 60).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 36).take 5 = ["והוא", "דעביד", "טיף", "להדי", "טיף"]) ∧
    (dripExempt true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 63).take 7 = ["אוכל", "אדם", "ענבים", "ותאנים", "בלילה", "ואינו", "חושש"]) ∧
    (mustWorry true n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.DripAfterDrip
