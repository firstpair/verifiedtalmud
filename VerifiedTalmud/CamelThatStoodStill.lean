import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 22a:11–12. Code the storekeeper as one and the owner of the camel as two. The first flag records that the camel stood, the second that it could have been led on. A camel that stops to urinate cannot be moved. He reports this in the name of Rav Ika, who has no catalog entry. -/
namespace Talmud.CamelThatStoodStill
open Catalog

def paragraph11 : List String := ["אי", "הכי", "אימא", "סיפא", "אם", "הניח", "חנווני", "נרו", "מבחוץ", "חנווני", "חייב", "ואי", "במסכסכת", "אמאי", "חייב", "בשעמדה"]
def paragraph12 : List String := ["עמדה", "וסכסכה", "כ\"ש", "דחנווני", "פטור", "ובעל", "גמל", "חייב", "אמר", "רב", "הונא", "בר", "מנוח", "משמיה", "דרב", "איקא", "הכא", "במאי", "עסקינן", "כגון", "שעמדה", "להטיל", "מימיה"]

def words : List String := paragraph11 ++ paragraph12
abbrev liableParty (lampOutside : Bool) : Nat := if lampOutside then 1 else 2
abbrev ownerAtFault (stood couldMoveOn : Bool) := stood && couldMoveOn

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-manoah» then decide ((words.drop 25).take 4 = ["רב", "הונא", "בר", "מנוח"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-manoah» = true ∧
     (words.drop 4).take 7 = ["אם", "הניח", "חנווני", "נרו", "מבחוץ", "חנווני", "חייב"]) ∧
    (liableParty true = 1 ∧ liableParty false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-huna-b-manoah» = true ∧
     (words.drop 35).take 4 = ["כגון", "שעמדה", "להטיל", "מימיה"]) ∧
    (ownerAtFault s false = false ∧ (ownerAtFault s true = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CamelThatStoodStill
