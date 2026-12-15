import VerifiedTalmud.Catalog
/-! 5a:6–7. The flags mark an uncircumcised man and that his brothers died from circumcision. Such a man is a full Jew, so the baraita must mean one who refuses circumcision. The flags mark a transgressor who is the same as the uncircumcised case and one who worships idols. If the clause is not redundant it means idolatry, as Rav Anan holds. -/
namespace Talmud.UncircumcisedAndTheTransgressor
open Catalog

def paragraph6 : List String := ["לימא", "מסייע", "ליה", "הכל", "שוחטין", "ואפילו", "כותי", "ואפילו", "ערל", "ואפילו", "ישראל", "מומר", "האי", "ערל", "ה\"ד", "אילימא", "שמתו", "אחיו", "מחמת", "מילה", "האי", "ישראל", "מעליא", "הוא", "אלא", "פשיטא", "מומר", "לערלות"]
def paragraph7 : List String := ["אימא", "סיפא", "ואפילו", "ישראל", "מומר", "ה\"ד", "אי", "מומר", "לדבר", "אחד", "היינו", "מומר", "לערלות", "אלא", "לאו", "מומר", "לעבודת", "כוכבים", "וכדרב", "ענן"]

def words : List String := paragraph6 ++ paragraph7
abbrev fullJew (uncircumcised brothersDied : Bool) : Bool := !uncircumcised || brothersDied
abbrev supportsAnan (sameAsUncircumcision idolatry : Bool) : Bool := !sameAsUncircumcision && idolatry

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 47).take 1 = ["ענן"]) else
  false

theorem textualCase (u d : Bool) :
    (inPassage «rav-anan» = true ∧
     (words.drop 15).take 9 = ["אילימא", "שמתו", "אחיו", "מחמת", "מילה", "האי", "ישראל", "מעליא", "הוא"]) ∧
    (fullJew u d = true ↔ u = false ∨ d = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases d <;> decide

theorem consequence (s i : Bool) :
    (inPassage «rav-anan» = true ∧
     (words.drop 41).take 7 = ["אלא", "לאו", "מומר", "לעבודת", "כוכבים", "וכדרב", "ענן"]) ∧
    (supportsAnan s i = true ↔ s = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.UncircumcisedAndTheTransgressor
