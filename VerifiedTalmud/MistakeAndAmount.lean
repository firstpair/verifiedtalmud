import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MistakeAndAmount
open Catalog

/- SOURCE: Ketubot 11b:12–15.
MODELING: Compare the proposed partial and total readings of mistaken transaction in the dispute over the two-hundred contract. Keep Rava's reclassification of the distinct wood-injury case separate from total cancellation. -/

def partialLoss (p : Person) (award : Nat) := p=«rav-sheshet» ∧ award=100

def totalLoss (p : Person) (award : Nat) := p=rava ∧ award=0

def balance (award : Nat) (reduction : Nat) := award+reduction=200

def attribution12 : List String := ["ואמר", "רב", "חייא", "בר", "אבין", "אמר", "רב", "ששת", "זאת", "אומרת", "כנסה", "בחזקת", "בתולה", "ונמצאת", "בעולה", "יש", "לה", "כתובה", "מנה", "ומתיב", "רב", "נחמן", "הנושא", "את", "האשה", "ולא", "מצא", "לה", "בתולים", "היא", "אומרת", "משארסתני", "נאנסתי", "ונסתחפה", "שדהו", "והוא", "אומר", "לא", "כי", "אלא", "עד", "שלא", "אירסתיך", "והיה", "מקחי", "מקח", "טעות", "ולית", "לה", "כלל"]
def attribution13 : List String := ["ואמר", "להו", "רב", "חייא", "בר", "אבין", "אפשר", "רב", "עמרם", "וכל", "גדולי", "הדור", "יתבי", "כי", "אמר", "רב", "ששת", "להא", "שמעתא", "וקשיא", "להו", "ושני", "מאי", "מקח", "טעות", "נמי", "ממאתים", "אבל", "מנה", "אית", "לה", "ואת", "אמרת", "לית", "לה", "כלל"]

def participant (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((attribution12.drop 1).take 4 = ["רב", "חייא", "בר", "אבין"]) else
  if p = «rav-nachman-b-yaakov» then decide ((attribution12.drop 20).take 2 = ["רב", "נחמן"]) else
  if p = «rav-amram» then decide ((attribution13.drop 7).take 2 = ["רב", "עמרם"]) else
  false

theorem financialDistinction (award : Nat) (reduction : Nat) : (participant «rav-hiyya-b-avin» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-amram» = true) ∧
    (balance award reduction → (partialLoss «rav-sheshet» award ∨ totalLoss rava award) → (0<award ↔ reduction=100)) := by
  refine ⟨by decide, ?_⟩
  unfold partialLoss totalLoss balance at *
  grind

theorem oneHundredIsNotTotalCancellation (award : Nat) (reduction : Nat) : (participant «rav-hiyya-b-avin» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-amram» = true) ∧
    (balance award reduction → award=100 → partialLoss «rav-sheshet» award ∧ ¬totalLoss rava award ∧ 0<reduction) := by
  refine ⟨by decide, ?_⟩
  unfold partialLoss totalLoss balance at *
  grind

end Talmud.MistakeAndAmount
