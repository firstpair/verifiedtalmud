import VerifiedTalmud.Catalog
/-! 47b:11. With other qualifications held fixed, one olive-bulk qualifies while one unit less does not. Use a positive integral scale. The two portion classes are disjoint and exhaustive. The second clause restates precisely the cases omitted by the first. -/
namespace Talmud.TheWaitersShareInZimmun
open Catalog

def words : List String := ["והשמש", "שאכל", "פחות", "מכזית:", "פשיטא", "איידי", "דתנא", "רישא", "כזית", "תנא", "סיפא", "פחות", "מכזית:"]

abbrev counts144 (portion olive : Nat) := olive ≤ portion

theorem textualCase (o : Nat) :
    ((words.drop 0).take 4 = ["והשמש", "שאכל", "פחות", "מכזית:"] ∧
     (words.drop 7).take 2 = ["רישא", "כזית"]) ∧
    (0 < o → counts144 o o ∧ ¬ counts144 (o-1) o) := by
  refine ⟨by decide, ?_⟩
  unfold counts144; omega

theorem consequence (p o : Nat) :
    ((words.drop 5).take 8 = ["איידי", "דתנא", "רישא", "כזית", "תנא", "סיפא", "פחות", "מכזית:"]) ∧
    (¬ counts144 p o ↔ p < o) := by
  refine ⟨by decide, ?_⟩
  unfold counts144; omega

end Talmud.TheWaitersShareInZimmun
