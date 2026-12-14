import VerifiedTalmud.Catalog
/-! 108b:21–22. The middle one too, besides the largest, since he may have been generous relative to the smallest. He waits until the middle ox is blemished and transfers its sanctity onto the largest; the flags mark the blemish and the transfer. -/
namespace Talmud.LargestOxConsecrated
open Catalog

def paragraph21 : List String := ["אמר", "שמואל", "חוששין", "אף", "לבינוני", "דלגבי", "קטן", "עין", "יפה", "הוא"]
def paragraph22 : List String := ["היכי", "עביד", "אמר", "רבי", "חייא", "בר", "רב", "ממתין", "לו", "עד", "שיומם", "ומחיל", "ליה", "לקדושתיה", "בגדול"]

def words : List String := paragraph21 ++ paragraph22
abbrev candidates (shmuelView : Bool) : Nat := if shmuelView then 2 else 1
abbrev resolved (blemished transferredToLargest : Bool) := blemished && transferredToLargest

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 2 = ["שמואל", "חוששין"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 14).take 4 = ["חייא", "בר", "רב", "ממתין"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 2).take 3 = ["חוששין", "אף", "לבינוני"]) ∧
    (candidates true = 2 ∧ candidates false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 17).take 4 = ["ממתין", "לו", "עד", "שיומם"]) ∧
    (resolved true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LargestOxConsecrated
