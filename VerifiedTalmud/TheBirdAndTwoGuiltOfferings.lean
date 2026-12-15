import VerifiedTalmud.Catalog
/-! 73a:12–13. The bird is included under the sin offering. The nazirite and the person purified of tzaraat appear under guilt offerings. The objection points to explicit coverage in Leviticus of one of the two guilt offerings. Restrict the comparison to this list. -/
namespace Talmud.TheBirdAndTwoGuiltOfferings
open Catalog

def paragraph12 : List String := ["(במדבר", "יח,", "ט)", "לכל", "חטאתם", "לרבות", "חטאת", "העוף", "סלקא", "דעתך", "אמינא", "נבילה", "היא", "קמ\"ל"]
def paragraph13 : List String := ["(במדבר", "יח,", "ט)", "לכל", "אשמם", "לרבות", "אשם", "נזיר", "ואשם", "מצורע", "אשם", "מצורע", "בהדיא", "כתיב", "ביה", "(ויקרא", "יד,", "יג)", "כי", "כחטאת", "האשם", "הוא", "לכהן"]

def words : List String := paragraph12 ++ paragraph13
inductive CaseKind where | bird | nazir | leper deriving DecidableEq
abbrev guilt (x : CaseKind) := decide (x ≠ .bird)
abbrev independent (x : CaseKind) := decide (x = .leper)

theorem textualCase  :
    ((words.drop 3).take 5 = ["לכל", "חטאתם", "לרבות", "חטאת", "העוף"] ∧
     (words.drop 17).take 7 = ["לכל", "אשמם", "לרבות", "אשם", "נזיר", "ואשם", "מצורע"]) ∧
    (guilt .bird = false ∧ guilt .nazir = true ∧ guilt .leper = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : CaseKind) :
    ((words.drop 24).take 5 = ["אשם", "מצורע", "בהדיא", "כתיב", "ביה"] ∧
     (words.drop 32).take 5 = ["כי", "כחטאת", "האשם", "הוא", "לכהן"]) ∧
    ((guilt x = true ∧ independent x = false) ↔ x = .nazir) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TheBirdAndTwoGuiltOfferings
