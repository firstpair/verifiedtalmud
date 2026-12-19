import VerifiedTalmud.Catalog
/-! 22a:19. The speaker on 22a is the amora Rabbi Elazar. He identifies the earlier tanna of the same name on 22b:1. With delivery witnesses the writing surface need not prevent erasure. Assume every other requirement is met. In this comparison the objection concerns an erasable text without the protection supplied by delivery witnesses. -/
namespace Talmud.ElazarIdentifiesDeliveryWitnessView
open Catalog

def words : List String := ["וחכמים", "מכשירין:", "מאן", "חכמים", "אמר", "רבי", "אלעזר"]

def context22bp1 : List String := ["ר'", "אלעזר", "היא", "דאמר", "עדי", "מסירה", "כרתי"]
def accepted (deliveryWitnesses erasable : Bool) : Bool := deliveryWitnesses || !erasable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 3 = ["אמר", "רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 7 = ["וחכמים", "מכשירין:", "מאן", "חכמים", "אמר", "רבי", "אלעזר"]) ∧
    ((context22bp1.drop 0).take 7 = ["ר'", "אלעזר", "היא", "דאמר", "עדי", "מסירה", "כרתי"] ∧ (accepted true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (deliveryWitnesses erasable : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 7 = ["וחכמים", "מכשירין:", "מאן", "חכמים", "אמר", "רבי", "אלעזר"]) ∧
    ((context22bp1.drop 0).take 7 = ["ר'", "אלעזר", "היא", "דאמר", "עדי", "מסירה", "כרתי"] ∧ (accepted deliveryWitnesses erasable = false ↔ deliveryWitnesses = false ∧ erasable = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases deliveryWitnesses <;> cases erasable <;> decide

end Talmud.ElazarIdentifiesDeliveryWitnessView
