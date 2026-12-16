import VerifiedTalmud.Catalog
/-! 135a:11. The two words introduce Abaye as speaker. The content continues on 135b. Read with 135a.10 and the opening of 135b. For an uncertain response to a claim, Abaye can accept liability on a direct claim while treating the present claim as one for another. Rava infers exemption even on a direct claim. -/
namespace Talmud.AbayesReplyAtTheEndOfBavaBatra135a
open Catalog

def words : List String := ["אביי", "אמר"]

abbrev liability120 (direct abaye : Bool) := direct && abaye

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["אביי", "אמר"]) ∧
    (words = ["אביי","אמר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["אביי", "אמר"]) ∧
    (liability120 d true ≠ liability120 d false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AbayesReplyAtTheEndOfBavaBatra135a
