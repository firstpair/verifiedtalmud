import VerifiedTalmud.Catalog
/-! 21b:1. Rabbi Yehuda ben Beteira includes all varieties. The text does not distinguish the two numbered catalog entries. Count positive whole days before Passover. The rule covers each remaining pre-Festival day once the thirty-day window opens. The passage concerns a condiment used slowly. -/
namespace Talmud.TheSaleWindowForKutah
open Catalog

def words : List String := ["ר'", "יהודה", "בן", "בתירא", "אומר", "כותח", "וכל", "מיני", "כותח", "אסור", "למכור", "שלשים", "יום", "קודם", "לפסח:"]

abbrev restricted771 (daysBefore : Nat) := 1 ≤ daysBefore ∧ daysBefore ≤ 30

theorem textualCase (d : Nat) :
    ((words.drop 0).take 15 = ["ר'", "יהודה", "בן", "בתירא", "אומר", "כותח", "וכל", "מיני", "כותח", "אסור", "למכור", "שלשים", "יום", "קודם", "לפסח:"]) ∧
    (0 < d → (¬ restricted771 d ↔ 31 ≤ d)) := by
  refine ⟨by decide, ?_⟩
  unfold restricted771
  omega

theorem consequence (d e : Nat) :
    ((words.drop 11).take 4 = ["שלשים", "יום", "קודם", "לפסח:"]) ∧
    (restricted771 d → 0 < e → e ≤ d → restricted771 e) := by
  refine ⟨by decide, ?_⟩
  unfold restricted771
  omega

end Talmud.TheSaleWindowForKutah
