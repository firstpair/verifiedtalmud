import VerifiedTalmud.Catalog
/-! 34b:2–4. A true flag marks the derivation from the word for burnt offering. The other derives the rule from lambs. The case of Rav Adda bar Ahava is the practical difference between them. -/
namespace Talmud.BirdBurntOfferingAtNight
open Catalog

def paragraph2 : List String := ["ותרוייהו", "מאי", "קא", "ממעטו", "פסולי", "מר", "מייתי", "לה", "מכבשים", "ומר", "מייתי", "לה", "מעולה"]
def paragraph3 : List String := ["והאמר", "רב", "אדא", "בר", "אהבה", "עולת", "העוף", "פסולה", "איכא", "בינייהו", "מאן", "דמייתי", "לה", "מכבשים", "כבשים", "אין", "אבל", "עולת", "העוף", "לא", "ומאן", "דמייתי", "לה", "מעולה", "אפילו", "עולת", "העוף", "נמי"]
def paragraph4 : List String := ["אלא", "אמר", "רב", "אשי", "כדתניא", "(ויקרא", "יז,", "ד)", "דם", "יחשב", "לאיש", "ההוא", "דם", "שפך", "לרבות", "את", "הזורק", "דברי", "רבי", "ישמעאל"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev included (fromBurntOffering : Bool) := fromBurntOffering

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-ahavah-(ii)» then decide ((words.drop 15).take 3 = ["אדא", "בר", "אהבה"]) else
  if p = «rav-ashi» then decide ((words.drop 44).take 1 = ["אשי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 60).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-adda-b-ahavah-(ii)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 23).take 10 = ["מאן", "דמייתי", "לה", "מכבשים", "כבשים", "אין", "אבל", "עולת", "העוף", "לא"]) ∧
    (included f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-adda-b-ahavah-(ii)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 33).take 8 = ["ומאן", "דמייתי", "לה", "מעולה", "אפילו", "עולת", "העוף", "נמי"]) ∧
    (included a ≠ included b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BirdBurntOfferingAtNight
