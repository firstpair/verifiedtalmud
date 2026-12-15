import VerifiedTalmud.Catalog
/-! 22b:19. The first flag marks that he saw it, the second that he only heard it from others. He says “I saw” (חזינא): his report is first-hand. להו (“them”) is plural: he saw more than one, Abaye and, as 23a:1 continues, Rava. Plurality is modeled as more than one person seen. -/
namespace Talmud.HiyyaBarAvinSawThemBow
open Catalog

def words : List String := ["אמר", "רב", "חייא", "בר", "אבין", "חזינא", "להו", "לאביי"]

abbrev firstHand (saw heardFromOthers : Bool) : Bool := saw && !heardFromOthers
abbrev plural (seen : Nat) : Bool := decide (1 < seen)

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «abaye» then decide ((words.drop 7).take 1 = ["לאביי"]) else
  false

theorem textualCase (s h : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 8 = ["אמר", "רב", "חייא", "בר", "אבין", "חזינא", "להו", "לאביי"]) ∧
    (firstHand s h = true ↔ s = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem consequence  :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 2 = ["חזינא", "להו"]) ∧
    (plural 2 = true ∧ plural 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HiyyaBarAvinSawThemBow
