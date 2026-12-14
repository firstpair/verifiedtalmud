import VerifiedTalmud.Catalog
/-! 24b:7–8. The flags mark that a provisional guilt-offering may be a gift and that there is a doubtful sin. If gifts are allowed, the offering is brought regardless, so the other sin adds nothing. He attributes the mishna to those who told Bava ben Buta to wait for a doubt: without the gift option, only a doubtful sin allows the offering. -/
namespace Talmud.WaitForADoubtfulSin
open Catalog

def paragraph7 : List String := ["ר'", "אליעזר", "אומר", "יקרב", "כו':", "לר\"א", "ל\"ל", "חטא", "הא", "א\"ר", "אליעזר", "אשם", "תלוי", "בנדבה", "אתי", "דתנן", "ר\"א", "אומר", "מתנדב", "אדם", "אשם", "תלוי", "בכל", "יום"]
def paragraph8 : List String := ["אמר", "רב", "אשי", "ר\"א", "דאמרו", "לו", "הוא", "דתנן", "אלא", "אומרים", "לו", "המתן", "עד", "שתכנס", "לבית", "הספק:"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayBringProvisional (giftAllowed doubt : Bool) : Bool := giftAllowed || doubt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 4 = ["אליעזר", "אשם", "תלוי", "בנדבה"]) else
  if p = «rav-ashi» then decide ((words.drop 24).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 5 = ["אליעזר", "אשם", "תלוי", "בנדבה", "אתי"]) ∧
    (mayBringProvisional true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 32).take 8 = ["אלא", "אומרים", "לו", "המתן", "עד", "שתכנס", "לבית", "הספק:"]) ∧
    (mayBringProvisional false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WaitForADoubtfulSin
