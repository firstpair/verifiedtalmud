import VerifiedTalmud.Catalog
/-! 69b:4–5. Rabbi Yosei holds that one who says “the leg of this is a burnt offering” consecrates the whole animal. The flags mark consecration of a limb and Rabbi Yosei’s view. The baraita derives from “of it” that only the part is consecrated and not the whole, so they do not share his premise. -/
namespace Talmud.LegOfThisOneABurntOffering
open Catalog

def paragraph4 : List String := ["ומנא", "תימרא", "דתנן", "אמר", "רבי", "יוסי", "והלא", "במוקדשים", "האומר", "רגלה", "של", "זו", "עולה", "כולה", "עולה", "אף", "כשיאמר", "רגל", "של", "זו", "תחת", "זו", "תהא", "כולה", "תמורה", "תחתיה"]
def paragraph5 : List String := ["למאן", "קא", "מהדר", "ליה", "אילימא", "לרבי", "מאיר", "ורבי", "יהודה", "מי", "אית", "להו", "האי", "סברא", "והתניא", "יכול", "האומר", "רגלה", "של", "זו", "עולה", "תהא", "כולה", "עולה", "תלמוד", "לומר", "(ויקרא", "כז,", "ט)", "כל", "אשר", "יתן", "ממנו", "לה'", "יהיה", "קדש", "ממנו", "קדש", "ולא", "כולו", "קדש"]

def words : List String := paragraph4 ++ paragraph5
abbrev wholeConsecrated (limbConsecrated yoseView : Bool) : Bool := limbConsecrated && yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 2 = ["רבי", "יוסי"]) else
  if p = «rabbi-meir» then decide ((words.drop 31).take 2 = ["לרבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 33).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 7 = ["האומר", "רגלה", "של", "זו", "עולה", "כולה", "עולה"]) ∧
    (wholeConsecrated true true = true ∧ wholeConsecrated false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (l y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 62).take 5 = ["ממנו", "קדש", "ולא", "כולו", "קדש"]) ∧
    (wholeConsecrated true false = false ∧ (wholeConsecrated l y = true ↔ l = true ∧ y = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases y <;> decide

end Talmud.LegOfThisOneABurntOffering
