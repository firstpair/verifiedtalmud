import VerifiedTalmud.Catalog
/-! 43b:13–16. Use an ordinal severity scale for this objection. A proposed higher penalty cannot be derived by this inference alone. Both actual penalties have the same rank d. Applying the ceiling to that pair leaves the common rank unchanged, so it cannot yield the lower rank posited in the question. -/
namespace Talmud.TheCeilingOnAnInferredPenalty
open Catalog

def paragraph13 : List String := ["מאי", "קלות", "ומאי", "חמורות", "אילימא", "קלות", "מעשר", "חמורות", "תרומה", "הייתי", "אומר", "במיתה", "השתא", "נמי", "הא", "במיתה"]
def paragraph14 : List String := ["[ותו]", "ואי", "לא", "נאמר", "הייתי", "אומר", "במיתה", "דיו", "לבא", "מן", "הדין", "להיות", "כנדון"]
def paragraph15 : List String := ["אלא", "קלות", "טומאת", "שרץ", "חמורות", "טומאת", "מת"]
def paragraph16 : List String := ["ובמאי", "אי", "בתרומה", "אידי", "ואידי", "הוא", "במיתה", "ותו", "לכך", "נאמרו", "חמורות", "דבלאו", "הא", "במיתה", "היא", "(ואי", "לא", "נאמר", "הייתי", "אומר", "במיתה", "דיו", "לבא", "מן", "הדין", "להיות", "כנדון)"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev capped1946 (source proposed : Nat) := min source proposed

theorem textualCase (s p : Nat) :
    ((words.drop 5).take 4 = ["קלות", "מעשר", "חמורות", "תרומה"] ∧
     (words.drop 23).take 6 = ["דיו", "לבא", "מן", "הדין", "להיות", "כנדון"]) ∧
    (capped1946 s p < p ↔ s < p) := by
  refine ⟨by decide, ?_⟩
  unfold capped1946
  omega

theorem consequence (l d : Nat) :
    ((words.drop 29).take 7 = ["אלא", "קלות", "טומאת", "שרץ", "חמורות", "טומאת", "מת"] ∧
     (words.drop 37).take 6 = ["אי", "בתרומה", "אידי", "ואידי", "הוא", "במיתה"]) ∧
    (l < d → l < capped1946 d d) := by
  refine ⟨by decide, ?_⟩
  unfold capped1946
  omega

end Talmud.TheCeilingOnAnInferredPenalty
