import VerifiedTalmud.Catalog
/-! 26b:1. Rava at 26a:17 specifies a sale by the seven representatives in the townspeople’s presence. The example of beer illustrates ordinary use of the proceeds. Compare only the stated joint authorization with a hypothetical alternative allowing either element. -/
namespace Talmud.OrdinaryUseOfTheSynagogueProceeds
open Catalog

def words : List String := ["למישתא", "ביה", "שיכרא", "שפיר", "דמי"]

def context26ap17 : List String := ["אמר", "רבא", "לא", "שנו", "אלא", "שלא", "מכרו", "שבעה", "טובי", "העיר", "במעמד", "אנשי", "העיר", "אבל", "מכרו", "שבעה", "טובי", "העיר", "במעמד", "אנשי", "העיר", "אפילו"]
abbrev release2065 (seven assembly : Bool) := seven && assembly
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context26ap17.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["למישתא", "ביה", "שיכרא", "שפיר", "דמי"]) ∧
    (release2065 s true ≠ release2065 s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["למישתא", "ביה", "שיכרא", "שפיר", "דמי"]) ∧
    (release2065 s a ≠ (s || a) ↔ s ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.OrdinaryUseOfTheSynagogueProceeds
