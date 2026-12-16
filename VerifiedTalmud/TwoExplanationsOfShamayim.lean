import VerifiedTalmud.Catalog
/-! 12a:19. Rabbi Yosei bar Ḥanina reads water is there. The baraita also includes water. The baraita adds fire and depicts the firmament as formed from the mixture. -/
namespace Talmud.TwoExplanationsOfShamayim
open Catalog

def words : List String := ["מאי", "שמים", "א\"ר", "יוסי", "בר", "חנינא", "ששם", "מים", "במתניתא", "תנא", "אש", "ומים", "מלמד", "שהביאן", "הקב\"ה", "וטרפן", "זה", "בזה", "ועשה", "מהן", "רקיע"]

abbrev elements341 (baraita : Bool) := if baraita then ["fire","water"] else ["water"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 3).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 6).take 2 = ["ששם", "מים"] ∧
     (words.drop 8).take 4 = ["במתניתא", "תנא", "אש", "ומים"]) ∧
    ("water" ∈ elements341 b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 12).take 9 = ["מלמד", "שהביאן", "הקב\"ה", "וטרפן", "זה", "בזה", "ועשה", "מהן", "רקיע"]) ∧
    ((elements341 b).length = 2 ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoExplanationsOfShamayim
