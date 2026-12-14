import VerifiedTalmud.Catalog
/-! 112a:1–3. The first flag marks a permanent knot, the second a knot of a craftsman. These knots are permanent but not a craftsman’s, so there is no sin offering, though they are prohibited by rabbinic law. The first flag marks a loose hairnet, the second that the woman protects her hair. She unties it rather than pulling it off, so the knot is not permanent. -/
namespace Talmud.KnotsOfTheShipAndTheHairnet
open Catalog

def paragraph1 : List String := ["קיטרא", "דקטרי", "בזממא", "וקיטרא", "דקטרי", "באיסטרידא", "חיובא", "הוא", "דליכא", "הא", "איסורא", "איכא", "ויש", "שמותרין", "לכתחילה", "ומאי", "ניהו", "קושרת", "מפתחי", "חלוקה:"]
def paragraph2 : List String := ["מפתח", "חלוקה:", "פשיטא", "לא", "צריכא", "דאית", "ליה", "תרי", "דשי", "מהו", "דתימא", "חדא", "מינייהו", "בטולי", "מבטיל", "קא", "משמע", "לן:"]
def paragraph3 : List String := ["וחוטי", "סבכה:", "פשיטא", "לא", "צריכא", "דרויחא", "לה", "מהו", "דתימא", "מישלף", "שלפא", "לה", "קא", "משמע", "לן", "דאשה", "חסה", "על", "שערה", "ומישרא", "שריא", "לה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev sinOffering (permanent craftsman : Bool) := permanent && craftsman
abbrev hairnetPermitted (loose caresForHair : Bool) := !loose || caresForHair

theorem textualCase (p : Bool) :
    ((words.drop 6).take 6 = ["חיובא", "הוא", "דליכא", "הא", "איסורא", "איכא"]) ∧
    (sinOffering p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 53).take 4 = ["דאשה", "חסה", "על", "שערה"]) ∧
    (hairnetPermitted true true = true ∧ hairnetPermitted true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KnotsOfTheShipAndTheHairnet
