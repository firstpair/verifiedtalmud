import VerifiedTalmud.Catalog
/-! 10b:11. Judah and Tamar are identified in 10b:10 and in the aligned explanation. The first occurrence is in Judah’s admission about Tamar. The second is spoken by the heavenly voice. Mark the answer from the heavenly voice separately from the admission whose grounds are questioned. -/
namespace Talmud.TheTwoSpeakersOfMimmenni
open Catalog

def words : List String := ["צדקה", "ממני", "מנא", "ידע", "יצתה", "בת", "קול", "ואמרה", "ממני", "יצאו", "כבושים"]

inductive Voice1736 where | judah | heavenly deriving DecidableEq
abbrev reading1736 : Voice1736 → Bool | .judah => false | .heavenly => true
def inPassage (p : Person) : Bool := [«judah»,«tamar»].contains p

theorem textualCase  :
    (inPassage «judah» = true ∧
     inPassage «tamar» = true ∧
     (words.drop 0).take 2 = ["צדקה", "ממני"] ∧
     (words.drop 8).take 3 = ["ממני", "יצאו", "כבושים"]) ∧
    (words[1]? = words[8]? ∧ reading1736 .judah ≠ reading1736 .heavenly) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Voice1736) :
    (inPassage «judah» = true ∧
     inPassage «tamar» = true ∧
     (words.drop 2).take 2 = ["מנא", "ידע"] ∧
     (words.drop 4).take 4 = ["יצתה", "בת", "קול", "ואמרה"]) ∧
    (reading1736 v = true ↔ v = .heavenly) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TheTwoSpeakersOfMimmenni
