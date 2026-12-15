import VerifiedTalmud.Catalog
/-! 61b:12–13. The first flag marks that she is suspected of swapping, the others that food is given or taken. Because she swaps, both directions are tithed. The first flag marks Rabbi Shimon ben Elazar’s view, the second that the ḥaver’s wife is impure. The first Tanna permits it while she is impure; Rabbi Shimon ben Elazar forbids it even then. -/
namespace Talmud.GrindingBesideTheIgnorantMansWife
open Catalog

def paragraph12 : List String := ["ולעלמא", "לא", "חיישינן", "והתנן", "הנותן", "לפונדקית", "מעשר", "את", "שהוא", "נותן", "לה", "ואת", "שהוא", "נוטל", "הימנה", "מפני", "שמחלפת", "התם", "מוריא", "ואמרה", "בר", "בי", "רב", "ליכול", "חמימא", "ואנא", "איכול", "קרירא"]
def paragraph13 : List String := ["ואכתי", "לעלמא", "לא", "חיישינן", "והתניא", "אשת", "חבר", "טוחנת", "עם", "אשת", "עם", "הארץ", "בזמן", "שהיא", "טמאה", "אבל", "לא", "בזמן", "שהיא", "טהורה", "ר\"ש", "בן", "אלעזר", "אומר", "אף", "בזמן", "שהיא", "טמאה", "לא", "תטחון", "מפני", "שחברתה"]

def words : List String := paragraph12 ++ paragraph13
abbrev tithesBoth (suspectedOfSwapping : Bool) (gives takes : Bool) : Bool := suspectedOfSwapping && (gives || takes)
abbrev mayGrind (shimonView impure : Bool) : Bool := impure && !shimonView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 50).take 1 = ["אלעזר"]) else
  false

theorem textualCase (g k : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 4).take 11 = ["הנותן", "לפונדקית", "מעשר", "את", "שהוא", "נותן", "לה", "ואת", "שהוא", "נוטל", "הימנה"]) ∧
    (tithesBoth true g k = true ↔ (g = true ∨ k = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases k <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 52).take 6 = ["אף", "בזמן", "שהיא", "טמאה", "לא", "תטחון"]) ∧
    (mayGrind false true = true ∧ mayGrind true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.GrindingBesideTheIgnorantMansWife
