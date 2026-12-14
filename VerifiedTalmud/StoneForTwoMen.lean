import VerifiedTalmud.Catalog
/-! 45b:2. The stone was a load for two men, more than one witness can lift. If he dies when it is cast on his chest, the obligation is fulfilled; the flags mark casting and death. -/
namespace Talmud.StoneForTwoMen
open Catalog

def words : List String := ["ואם", "לאו", "עד", "השני", "נוטל", "את", "האבן:", "נוטל", "והתניא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "אבן", "היתה", "שם", "משוי", "שני", "בני", "אדם", "נוטלה", "ונותנה", "על", "לבו", "אם", "מת", "בה", "יצא", "וליטעמיך", "תיקשי", "לך", "היא", "גופא", "משוי", "שני", "בני", "אדם", "נוטלה", "ונותנה", "על", "לבו"]

abbrev fulfilled (cast died : Bool) := cast && died

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 10).take 4 = ["שמעון", "בן", "אלעזר", "אומר"]) else
  false

theorem textualCase (men witness : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 17).take 5 = ["משוי", "שני", "בני", "אדם", "נוטלה"]) ∧
    (men = 2 → witness = 1 → witness < men) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 25).take 4 = ["אם", "מת", "בה", "יצא"]) ∧
    (fulfilled true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.StoneForTwoMen
