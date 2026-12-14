import VerifiedTalmud.Catalog
/-! 57b:6–7. The first flag says the person is subject to the ban on destroying the beard, the second that the whole head is rounded. Only one subject to destroying is subject to rounding, and women are not. The first flag says the one rounded is himself punishable, the second that the whole head is rounded. The rounder is liable only where the rounded is, and a minor is not punishable. The catalog has both rav-adda-b-ahavah-(i) and rav-adda-b-achvah; Rav Huna’s colleague is taken as the first, which is assumed. -/
namespace Talmud.RoundingTheHeadOfWomenAndMinors
open Catalog

def paragraph6 : List String := ["מכדי", "תרוייהו", "סבירא", "הקפת", "כל", "הראש", "שמה", "הקפה", "במאי", "קמיפלגי", "רב", "הונא", "סבר", "(ויקרא", "יט,", "כז)", "לא", "תקיפו", "פאת", "ראשכם", "ולא", "תשחית", "[את]", "פאת", "זקנך", "כל", "שיש", "לו", "השחתה", "יש", "לו", "הקפה", "והני", "נשי", "הואיל", "וליתנהו", "בהשחתה", "ליתנהו", "נמי", "בהקפה"]
def paragraph7 : List String := ["ורב", "אדא", "בר", "אהבה", "סבר", "אחד", "המקיף", "ואחד", "הניקף", "במשמע", "ואיתקש", "מקיף", "לניקף", "כל", "היכא", "דניקף", "מיחייב", "מקיף", "נמי", "מיחייב", "והאי", "קטן", "הואיל", "והוא", "גופיה", "לאו", "בר", "עונשין", "הוא", "דמיחייב", "מקיף", "נמי", "לא", "מיחייב"]

def words : List String := paragraph6 ++ paragraph7
abbrev hunaForbids (subjectToDestroying wholeHead : Bool) := subjectToDestroying && wholeHead
abbrev addaForbids (roundedPunishable wholeHead : Bool) := roundedPunishable && wholeHead

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 10).take 3 = ["רב", "הונא", "סבר"]) else
  if p = «rav-adda-b-ahavah-(i)» then decide ((words.drop 40).take 5 = ["ורב", "אדא", "בר", "אהבה", "סבר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 25).take 7 = ["כל", "שיש", "לו", "השחתה", "יש", "לו", "הקפה"]) ∧
    (hunaForbids d true = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 53).take 7 = ["כל", "היכא", "דניקף", "מיחייב", "מקיף", "נמי", "מיחייב"]) ∧
    (addaForbids p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RoundingTheHeadOfWomenAndMinors
