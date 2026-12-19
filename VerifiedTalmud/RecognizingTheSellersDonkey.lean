import VerifiedTalmud.Catalog
/-! 44b:9. Under Rav Pappa’s distinction for a sale without warranty, take the admission about the donkey’s offspring to preclude a claim that the seller had no title. Model this route to reimbursement only. Rav Zevid rejects even this recourse. The buyer’s admission eliminates the difference for the question of witness interest. -/
namespace Talmud.RecognizingTheSellersDonkey
open Catalog

def words : List String := ["הכא", "במאי", "עסקינן", "במכיר", "בה", "שהיא", "בת", "חמורו"]

def context44bp8 : List String := ["והאמר", "רב", "פפא", "אע\"ג", "דאמור", "רבנן", "המוכר", "שדה", "לחבירו", "שלא", "באחריות", "ובא", "בע\"ח", "וטרפה", "אינו", "חוזר", "עליו", "נמצאת", "שאינה", "שלו", "חוזר", "עליו"]
def context44bp10 : List String := ["ורב", "זביד", "אמר", "אפילו", "נמצאת", "שאינה", "שלו", "אינו", "חוזר", "עליו", "דא\"ל", "להכי", "זביני", "לך", "שלא", "באחריות"]
def exposure (pappa recognizes strangerTitle : Bool) := pappa && !recognizes && strangerTitle
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context44bp8.drop 0).take 3 = ["והאמר", "רב", "פפא"]) else
  if p = «rav-zevid» then decide ((context44bp10.drop 0).take 3 = ["ורב", "זביד", "אמר"]) else
  false

theorem textualCase (admitted claim : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 5 = ["במכיר", "בה", "שהיא", "בת", "חמורו"]) ∧
    (((context44bp8.drop 17).take 5 = ["נמצאת", "שאינה", "שלו", "חוזר", "עליו"]) ∧ (exposure true admitted claim = true ↔ admitted = false ∧ claim = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases admitted <;> cases claim <;> decide

theorem consequence (admitted claim : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 3).take 5 = ["במכיר", "בה", "שהיא", "בת", "חמורו"]) ∧
    (((context44bp8.drop 17).take 5 = ["נמצאת", "שאינה", "שלו", "חוזר", "עליו"] ∧ (context44bp10.drop 3).take 7 = ["אפילו", "נמצאת", "שאינה", "שלו", "אינו", "חוזר", "עליו"]) ∧ (exposure true admitted claim ≠ exposure false admitted claim ↔ admitted = false ∧ claim = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases admitted <;> cases claim <;> decide

end Talmud.RecognizingTheSellersDonkey
