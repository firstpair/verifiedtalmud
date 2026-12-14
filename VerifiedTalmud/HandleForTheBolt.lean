import VerifiedTalmud.Catalog
/-! 102a:10. The flag records that a handle was made for the bolt. This follows the ruling stated at the end of the paragraph. -/
namespace Talmud.HandleForTheBolt
open Catalog

def words : List String := ["בעא", "מיניה", "רב", "נחומי", "בר", "זכריה", "מאביי", "עשה", "לו", "בית", "יד", "מהו", "אמר", "ליה", "בוכנא", "קאמרת", "איתמר", "אמר", "רב", "נחומי", "בר", "אדא", "עשה", "לו", "בית", "יד", "מותר"]

abbrev allowed (handle : Bool) := handle

def inPassage (p : Person) : Bool :=
  if p = «rav-nehumi-bar-zekharya» then decide ((words.drop 3).take 3 = ["נחומי", "בר", "זכריה"]) else
  if p = «abaye» then decide ((words.drop 6).take 1 = ["מאביי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-nehumi-bar-zekharya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 5 = ["עשה", "לו", "בית", "יד", "מהו"]) ∧
    (allowed h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-nehumi-bar-zekharya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 22).take 5 = ["עשה", "לו", "בית", "יד", "מותר"]) ∧
    (allowed a ≠ allowed b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HandleForTheBolt
