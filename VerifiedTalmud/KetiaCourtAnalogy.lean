import VerifiedTalmud.Catalog
/-! 10b:12. The court endorses cutting off the sore in the emperor’s analogy. Ketia is the subject of the story. Leaving it in place was the other option. This records the counsellors’ answer alone. Ketia’s own reply follows later. -/
namespace Talmud.KetiaCourtAnalogy
open Catalog

def words : List String := ["קטיעה", "בר", "שלום", "מאי", "הוי", "דההוא", "קיסרא", "דהוה", "סני", "ליהודאי", "אמר", "להו", "לחשיבי", "דמלכותא", "מי", "שעלה", "לו", "נימא", "ברגלו", "יקטענה", "ויחיה", "או", "יניחנה", "ויצטער", "אמרו", "לו", "יקטענה", "ויחיה"]

inductive Proposal where
  | cutOff
  | leaveInPlace
def endorsedByCounsellors : Proposal → Bool
  | .cutOff => true
  | .leaveInPlace => false

def inPassage (p : Person) : Bool :=
  if p = «ketiya-b-shalom» then decide ((words.drop 0).take 3 = ["קטיעה", "בר", "שלום"]) else
  false

theorem textualCase  :
    (inPassage «ketiya-b-shalom» = true ∧
     (words.drop 24).take 4 = ["אמרו", "לו", "יקטענה", "ויחיה"]) ∧
    (endorsedByCounsellors .cutOff = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Proposal) :
    (inPassage «ketiya-b-shalom» = true ∧
     (words.drop 21).take 3 = ["או", "יניחנה", "ויצטער"]) ∧
    (endorsedByCounsellors x = false ↔ x = .leaveInPlace) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [endorsedByCounsellors]

end Talmud.KetiaCourtAnalogy
