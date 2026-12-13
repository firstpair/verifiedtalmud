import VerifiedTalmud.Catalog
/-! 11a:18. At the level of Hebrew letters the second verb adds a mem after the first letter of the first verb. The two following words are identical. Neither interpretation is assigned to a particular sage. The two interpretations are distinguishable in the text, but a list with one position for each does not by itself decide which is Rav’s. Both possible assignments yield the same unordered positions. -/
namespace Talmud.RavAndShmuelOnTheTwoCityReadings
open Catalog

def words : List String := ["ויבן", "ערי", "מסכנות", "לפרעה", "רב", "ושמואל", "חד", "אמר", "שמסכנות", "את", "בעליהן", "וח\"א", "שממסכנות", "את", "בעליהן", "דאמר", "מר", "כל", "העוסק", "בבנין", "מתמסכן"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def harms := [8, 12]

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 3 = ["שמסכנות", "את", "בעליהן"] ∧
     (words.drop 12).take 3 = ["שממסכנות", "את", "בעליהן"]) ∧
    (let a := 8; let b := 12; let v := letters (words[a]?.getD ""); letters (words[b]?.getD "") = v.take 1 ++ (v.drop 1).take 1 ++ v.drop 1 ∧ (words.drop (a+1)).take 2 = (words.drop (b+1)).take 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 4 = ["רב", "ושמואל", "חד", "אמר"] ∧
     (words.drop 11).take 4 = ["וח\"א", "שממסכנות", "את", "בעליהן"]) ∧
    ((harms.reverse.reverse = harms) ∧ harms.reverse ≠ harms ∧ ∀ i, i ∈ harms.reverse ↔ i ∈ harms) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,by decide,fun i => List.mem_reverse⟩

end Talmud.RavAndShmuelOnTheTwoCityReadings
