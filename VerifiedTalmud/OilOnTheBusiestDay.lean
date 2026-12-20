import VerifiedTalmud.Catalog
/-! 107a:10. Use the aligned explanation’s Sukkot case. Assume six, four and three log respectively. Count thirteen bulls, two rams, fourteen festival lambs, two daily lambs and two on account of the Sabbath. Within the festival schedule hold the rams and ordinary lambs fixed. Allow up to thirteen bulls and up to two additional Sabbath lambs. This bounds that family only. -/
namespace Talmud.OilOnTheBusiestDay
open Catalog

def words : List String := ["פירשתי", "ואיני", "יודע", "מה", "פירשתי", "יביא", "כיום", "מרובה:"]
def context107ap19 : List String := ["פירשתי", "ואיני", "יודע", "מה", "פירשתי", "יביא", "כיום", "מרובה:", "תנא", "כיום", "טוב", "הראשון", "של", "חג", "שחל", "להיות", "בשבת:"]


def oil (bulls rams lambs : Nat) := 6 * bulls + 4 * rams + 3 * lambs

theorem count :
    ((context107ap19.drop 9).take 8 = ["כיום", "טוב", "הראשון", "של", "חג", "שחל", "להיות", "בשבת:"] ∧
     (words.drop 5).take 3 = ["יביא", "כיום", "מרובה:"]) ∧
    (oil 13 2 14 = 128 ∧ oil 13 2 (14 + 2 + 2) = 140) := by
  refine ⟨by decide, ?_⟩
  decide

theorem upperBound (b s : Nat) :
    ((context107ap19.drop 9).take 8 = ["כיום", "טוב", "הראשון", "של", "חג", "שחל", "להיות", "בשבת:"] ∧
     (words.drop 0).take 5 = ["פירשתי", "ואיני", "יודע", "מה", "פירשתי"]) ∧
    (b ≤ 13 → s ≤ 2 → oil b 2 (16+s) ≤ 140 ∧ (oil b 2 (16+s) = 140 ↔ b = 13 ∧ s = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold oil
  omega

end Talmud.OilOnTheBusiestDay
