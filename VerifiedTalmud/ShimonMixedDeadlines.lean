import VerifiedTalmud.Catalog
/-! 75b:13–15. Represent the two permitted periods by their last admissible units on one clock. Distinguish Rabbi Shimon’s proposal from the subsequent case of portions already mixed. Quantify the loss from the longer permission. This isolates the deadline issue behind the objection, without resolving it. -/
namespace Talmud.ShimonMixedDeadlines
open Catalog

def paragraph13 : List String := ["מתני׳", "אשם", "שנתערב", "בשלמים", "רבי", "שמעון", "אומר", "שניהם", "ישחטו", "בצפון", "ויאכלו", "כחמור", "שבהן"]
def paragraph14 : List String := ["אמרו", "לו", "אין", "מביאין", "קדשים", "לבית", "הפסול"]
def paragraph15 : List String := ["נתערבו", "חתיכות", "בחתיכות", "קדשי", "קדשים", "בקדשים", "קלים", "הנאכלין", "ליום", "אחד", "בנאכלין", "לשני", "ימים", "ולילה", "יאכלו", "כחמור", "שבהן:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
def safeTime (first second t : Nat) := t ≤ first ∧ t ≤ second

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 1 = ["שמעון"]) else
  false

theorem textualCase (a b t : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 3 = ["ויאכלו", "כחמור", "שבהן"] ∧
     (words.drop 27).take 7 = ["הנאכלין", "ליום", "אחד", "בנאכלין", "לשני", "ימים", "ולילה"]) ∧
    (safeTime a b t ↔ t ≤ min a b) := by
  refine ⟨by decide, ?_⟩
  unfold safeTime
  omega

theorem consequence (a b t : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 5 = ["אין", "מביאין", "קדשים", "לבית", "הפסול"] ∧
     (words.drop 34).take 3 = ["יאכלו", "כחמור", "שבהן:"]) ∧
    (safeTime a b t → (a < b → b-a ≤ b-t)) := by
  refine ⟨by decide, ?_⟩
  unfold safeTime
  omega

end Talmud.ShimonMixedDeadlines
