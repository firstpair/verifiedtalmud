import VerifiedTalmud.Catalog
/-! 52a:4–6. The first flag selects Rabbi Yishmael’s view; the second says the remainder was poured on the base. Rabbi Akiva describes the remainders as neither atoning nor coming to atone, so omitting them does not disqualify. One holds that omitting the remainders disqualifies the offering, the other that it does not. Rav Adda bar Ahava is left unnamed because the catalog has two Sages of that name. -/
namespace Talmud.RemaindersOfBloodAtTheBase
open Catalog

def paragraph4 : List String := ["א\"ר", "ישמעאל", "גג", "יסוד", "למה", "לי", "קרא", "ק\"ו", "הוא", "ומה", "שירי", "חטאת", "שאינה", "מכפרת", "טעונה", "גג", "יסוד", "תחלת", "עולה", "שמכפרת", "אינו", "דין", "שטעונה", "גג", "יסוד"]
def paragraph5 : List String := ["אמר", "רבי", "עקיבא", "ומה", "שירי", "חטאת", "שאין", "מכפרין", "ואין", "באין", "לכפר", "טעונה", "גג", "יסוד", "תחלת", "עולה", "שמכפרת", "ובאה", "לכפר", "אינו", "דין", "שטעונה", "גג", "יסוד", "אם", "כן", "מה", "ת\"ל", "אל", "יסוד", "מזבח", "העולה", "תן", "יסוד", "למזבח", "של", "עולה"]
def paragraph6 : List String := ["מאי", "בינייהו", "אמר", "רב", "אדא", "בר", "אהבה", "שירים", "מעכבים", "איכא", "בינייהו", "מר", "סבר", "מעכבי", "ומר", "סבר", "לא", "מעכבי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev validWithoutRemainders (yishmaelView pouredRemainders : Bool) : Bool := !yishmaelView || pouredRemainders

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 3 = ["א\"ר", "ישמעאל", "גג"]) else
  if p = «rabbi-akiva» then decide ((words.drop 25).take 4 = ["אמר", "רבי", "עקיבא", "ומה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 5 = ["שאין", "מכפרין", "ואין", "באין", "לכפר"]) ∧
    (validWithoutRemainders false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 73).take 7 = ["מר", "סבר", "מעכבי", "ומר", "סבר", "לא", "מעכבי"]) ∧
    (validWithoutRemainders true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RemaindersOfBloodAtTheBase
