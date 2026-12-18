import VerifiedTalmud.Catalog
/-! 56b:5–6. Assume thirty days for hair growth after purification as in the aligned explanation. Count prior credited days but exclude days of confirmed affliction. Compare exclusion with hypothetical credit at the same growth minimum. This isolates why the longer term matters. -/
namespace Talmud.HairGrowthAndTheLongTerm
open Catalog

def paragraph5 : List String := ["קתני", "מיהת", "לא", "אם", "אמרת", "בימי", "טומאה", "שכן", "מבטל", "בהן", "את", "הקודמין", "תאמר", "בימי", "חלוטו", "במאי", "אילימא", "בנזירות", "מועטת", "הא", "בעינן", "גידול", "שער"]
def paragraph6 : List String := ["אלא", "לאו", "בנזירות", "מרובה", "וקתני", "שאין", "עולין", "לו", "מן", "המנין", "אלמא", "לא", "סלקין", "ליה", "ש\"מ:"]

def words : List String := paragraph5 ++ paragraph6
abbrev remaining1967 (term prior : Nat) := max 30 (term-prior)

theorem textualCase (t p : Nat) :
    ((words.drop 16).take 7 = ["אילימא", "בנזירות", "מועטת", "הא", "בעינן", "גידול", "שער"]) ∧
    (remaining1967 t p = 30 ↔ t ≤ p+30) := by
  refine ⟨by decide, ?_⟩
  unfold remaining1967
  omega

theorem consequence (t p : Nat) :
    ((words.drop 23).take 10 = ["אלא", "לאו", "בנזירות", "מרובה", "וקתני", "שאין", "עולין", "לו", "מן", "המנין"]) ∧
    (remaining1967 t (p+1) < remaining1967 t p ↔ p+30 < t) := by
  refine ⟨by decide, ?_⟩
  unfold remaining1967
  omega

end Talmud.HairGrowthAndTheLongTerm
