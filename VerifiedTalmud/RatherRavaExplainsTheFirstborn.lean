import VerifiedTalmud.Catalog
/-! 19b:13. First flag: the paragraph opens with אלא (rather); second: a named Sage follows. A rejected explanation is replaced by a new one only when both hold; the explanation itself follows in the next paragraph, already cited. The paragraph is the three words אלא אמר רבא; it introduces Rava’s replacement explanation of the firstborn case. -/
namespace Talmud.RatherRavaExplainsTheFirstborn
open Catalog

def words : List String := ["אלא", "אמר", "רבא"]

abbrev replaces (rather named : Bool) : Bool := rather && named
abbrev introWords : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (r n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אלא", "אמר"]) ∧
    (replaces true true = true ∧ replaces r false = false ∧ replaces false n = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases n <;> decide

theorem consequence (k : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 1 = ["רבא"]) ∧
    (introWords = 3 ∧ (k + 1 = introWords → k = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold introWords
  omega

end Talmud.RatherRavaExplainsTheFirstborn
