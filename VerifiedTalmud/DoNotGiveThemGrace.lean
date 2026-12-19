import VerifiedTalmud.Catalog
/-! 20a:1–2. No encampment. Two lessons. -/
namespace Talmud.DoNotGiveThemGrace
open Catalog

def paragraph1 : List String := ["דאמר", "קרא", "(דברים", "ז,", "ב)", "לא", "תחנם", "לא", "תתן", "להם", "חנייה", "בקרקע", "האי", "לא", "תחנם", "מיבעי", "ליה", "דהכי", "קאמר", "רחמנא", "לא", "תתן", "להם", "חן"]
def paragraph2 : List String := ["א\"כ", "לימא", "קרא", "לא", "תחונם", "מאי", "לא", "תחנם", "שמע", "מינה", "תרתי"]

def words : List String := paragraph1 ++ paragraph2
abbrev two4686 : Nat := 2

theorem textualCase  :
    ((words.drop 7).take 5 = ["לא", "תתן", "להם", "חנייה", "בקרקע"]) ∧
    (two4686 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 6 = ["מאי", "לא", "תחנם", "שמע", "מינה", "תרתי"]) ∧
    (two4686 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoNotGiveThemGrace
