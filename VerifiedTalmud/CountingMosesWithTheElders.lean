import VerifiedTalmud.Catalog
/-! 16b:18. Use the number in the aligned mishna explanation and isolate the disputed additional seat. Model the Rabbis’ reading as an additional member. The quotation ends before the continuation of the verse. -/
namespace Talmud.CountingMosesWithTheElders
open Catalog

def words : List String := ["סנהדרי", "גדולה", "היתה:", "מ\"ט", "דרבנן", "דאמרי", "ומשה", "על", "גביהן", "אמר", "קרא", "(במדבר", "יא,", "טז)", "והתיצבו", "שם"]

abbrev council (includeHead : Bool) (elders : Nat) := elders + if includeHead then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 6).take 1 = ["ומשה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 0).take 3 = ["סנהדרי", "גדולה", "היתה:"] ∧
     (words.drop 6).take 3 = ["ומשה", "על", "גביהן"]) ∧
    (council true 70 = 71 ∧ council false 70 = 70) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 9).take 2 = ["אמר", "קרא"] ∧
     (words.drop 14).take 2 = ["והתיצבו", "שם"]) ∧
    (council true (2*n) % 2 = 1 ∧ council false (2*n) % 2 = 0) := by
  refine ⟨by decide, ?_⟩
  simp [council] <;> omega

end Talmud.CountingMosesWithTheElders
