import VerifiedTalmud.Catalog
/-! 44b:4–9. The first flag marks inclusion by “every meal offering of theirs”, the second a reason for doubt: the omer comes to permit the new grain and the jealousy offering to clarify sin. The inclusion overrides the doubt. Levi, who teaches the baraita, is taken to be Levi ben Sisi. The first flag marks inclusion by “every sin offering of theirs”, the second the doubt that a pinched bird is like a carcass. The verse includes it. -/
namespace Talmud.PriestsShareEveryOffering
open Catalog

def paragraph4 : List String := ["חטאת", "העוף", "דמה", "מתיר", "את", "בשרה", "לכהנים:", "מנא", "הני", "מילי", "דתני", "לוי"]
def paragraph5 : List String := ["(במדבר", "יח,", "ט)", "כל", "קרבנם", "לרבות", "לוג", "שמן", "של", "מצורע", "סלקא", "דעתך", "אמינא", "מן", "האש", "כתב", "רחמנא", "והאי", "לאו", "מותר", "מן", "האש", "הוא", "קמ\"ל:"]
def paragraph6 : List String := ["(במדבר", "יח,", "ט)", "לכל", "מנחתם", "לרבות", "מנחת", "עומר", "ומנחת", "הקנאות", "סלקא", "דעתך", "אמינא", "(שמות", "כט,", "לג)", "ואכלו", "אותם", "אשר", "כפר", "בהם", "ומנחת", "העומר", "להתיר", "אתיא", "ומנחת", "קנאות", "לברר", "עון", "קאתיא", "קמ\"ל:"]
def paragraph7 : List String := ["ולכל", "חטאתם", "לרבות", "חטאת", "העוף", "סלקא", "דעתך", "אמינא", "נבילה", "היא:"]
def paragraph8 : List String := ["לכל", "אשמם", "לרבות", "אשם", "נזיר", "ואשם", "מצורע", "סלקא", "דעתך", "אמינא", "להכשיר", "קאתו", "קמ\"ל"]
def paragraph9 : List String := ["אשם", "מצורע", "בהדיא", "כתיב", "ביה", "אלא", "לרבות", "אשם", "נזיר", "כאשם", "מצורע:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev priestsEat (verseIncludes doubtReason : Bool) := verseIncludes || !doubtReason

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 10).take 2 = ["דתני", "לוי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 41).take 5 = ["לרבות", "מנחת", "עומר", "ומנחת", "הקנאות"]) ∧
    (priestsEat true d = true ∧ priestsEat false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 67).take 5 = ["ולכל", "חטאתם", "לרבות", "חטאת", "העוף"]) ∧
    (priestsEat true true = true ∧ priestsEat false d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PriestsShareEveryOffering
