import VerifiedTalmud.Catalog
/-! 101b:6. The first flag marks meat cooked in milk, the second use for benefit rather than eating. It is forbidden to eat and permitted for benefit. “Holy people” is said both of meat in milk and of a tereifa; just as the tereifa is forbidden to eat and permitted for benefit, so is meat in milk. -/
namespace Talmud.MeatAndMilkForbiddenToEatOnly
open Catalog

def words : List String := ["דתניא", "ר'", "שמעון", "בן", "יהודה", "אומר", "משום", "רבי", "שמעון", "בשר", "בחלב", "אסור", "באכילה", "ומותר", "בהנאה", "שנאמר", "(דברים", "יד,", "כא)", "כי", "עם", "קדוש", "אתה", "לה'", "אלהיך", "לא", "תבשל", "גדי", "בחלב", "אמו", "ולהלן", "הוא", "אומר", "(שמות", "כב,", "ל)", "ואנשי", "קודש", "תהיון", "לי", "ובשר", "בשדה", "טריפה", "לא", "תאכלו", "מה", "להלן", "אסור", "באכילה", "ומותר", "בהנאה", "אף", "כאן", "אסור", "באכילה", "ומותר", "בהנאה"]

abbrev allowedUse (meatInMilk forBenefit : Bool) := !meatInMilk || forBenefit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 2).take 4 = ["שמעון", "בן", "יהודה", "אומר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 4 = ["משום", "רבי", "שמעון", "בשר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 6 = ["בשר", "בחלב", "אסור", "באכילה", "ומותר", "בהנאה"]) ∧
    (allowedUse true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 40).take 5 = ["ובשר", "בשדה", "טריפה", "לא", "תאכלו"]) ∧
    (allowedUse true true = true ∧ allowedUse true false = false ∧ allowedUse false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeatAndMilkForbiddenToEatOnly
