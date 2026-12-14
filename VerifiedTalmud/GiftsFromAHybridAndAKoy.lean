import VerifiedTalmud.Catalog
/-! 79b:14. The first flag marks a hybrid of a goat and a ewe, the second a koy. Both parents are of the flock, so the gifts are due. A koy is exempt from the gifts on his view, whatever the other parent. -/
namespace Talmud.GiftsFromAHybridAndAKoy
open Catalog

def words : List String := ["והא", "דתניא", "הזרוע", "והלחיים", "והקבה", "נוהגים", "בכוי", "ובכלאים", "ר'", "אליעזר", "אומר", "כלאים", "הבא", "מן", "העז", "ומן", "הרחל", "חייב", "במתנות", "מן", "הכוי", "פטור", "מן", "המתנות"]

abbrev giftsDue (sheepGoatHybrid koy : Bool) : Bool := sheepGoatHybrid && !koy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 8 = ["כלאים", "הבא", "מן", "העז", "ומן", "הרחל", "חייב", "במתנות"]) ∧
    (giftsDue true false = true ∧ giftsDue false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 5 = ["מן", "הכוי", "פטור", "מן", "המתנות"]) ∧
    (giftsDue h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.GiftsFromAHybridAndAKoy
