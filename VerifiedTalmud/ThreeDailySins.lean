import VerifiedTalmud.Catalog
/-! 164b:16. Rav Amram, citing Rav, lists sinful thoughts, relying on one’s prayer, and slander; any one of them is enough. The flags are the three sins. It asks how slander itself can be unavoidable (the answer, its “dust”, follows outside the cited paragraph). Without the first two, the claim rests on slander alone. -/
namespace Talmud.ThreeDailySins
open Catalog

def words : List String := ["אמר", "רב", "עמרם", "אמר", "רב", "שלש", "עבירות", "אין", "אדם", "ניצול", "מהן", "בכל", "יום", "הרהור", "עבירה", "ועיון", "תפלה", "ולשון", "הרע", "לשון", "הרע", "סלקא", "דעתך"]

abbrev unavoidable (sinfulThought relyingOnPrayer slander : Bool) := sinfulThought || relyingOnPrayer || slander

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 0).take 3 = ["אמר", "רב", "עמרם"]) else
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (p s t : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 14 = ["שלש", "עבירות", "אין", "אדם", "ניצול", "מהן", "בכל", "יום", "הרהור", "עבירה", "ועיון", "תפלה", "ולשון", "הרע"]) ∧
    (unavoidable true p s = true ∧ unavoidable t true s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 4 = ["לשון", "הרע", "סלקא", "דעתך"]) ∧
    (unavoidable false false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThreeDailySins
