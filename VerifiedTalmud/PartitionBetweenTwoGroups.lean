import VerifiedTalmud.Catalog
/-! 86b:2–3. Principle 1 follows the written consonants (“it shall be eaten” in one house); principle 2 follows the vocalized reading (“he shall eat” in one house). The plain Rabbi Shimon is taken as Rabbi Shimon bar Yoḥai. The flags mark the partition and the view that a Paschal lamb may be eaten in two groups. Only on that view may they eat. -/
namespace Talmud.PartitionBetweenTwoGroups
open Catalog

def paragraph2 : List String := ["במאי", "קמיפלגי", "רבי", "יהודה", "סבר", "יש", "אם", "למסורת", "ור'", "שמעון", "סבר", "יש", "אם", "למקרא"]
def paragraph3 : List String := ["היו", "יושבין", "ונפרסה", "מחיצה", "ביניהם", "לדברי", "האומר", "פסח", "נאכל", "בשתי", "חבורות", "אוכלין", "לדברי", "האומר", "אין", "הפסח", "נאכל", "בשתי", "חבורות", "אין", "אוכלין"]

def words : List String := paragraph2 ++ paragraph3
abbrev reading (p : Person) : Nat := if p = «rabbi-yehudah-b-ilai» then 1 else if p = «shimon-bar-yochai» then 2 else 0
abbrev continueEating (partitionSpread lambMayBeSplit : Bool) := !partitionSpread || lambMayBeSplit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 3 = ["רבי", "יהודה", "סבר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 8).take 3 = ["ור'", "שמעון", "סבר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 12 = ["רבי", "יהודה", "סבר", "יש", "אם", "למסורת", "ור'", "שמעון", "סבר", "יש", "אם", "למקרא"]) ∧
    (reading «rabbi-yehudah-b-ilai» = 1 ∧ reading «shimon-bar-yochai» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 7 = ["לדברי", "האומר", "פסח", "נאכל", "בשתי", "חבורות", "אוכלין"]) ∧
    (continueEating true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PartitionBetweenTwoGroups
