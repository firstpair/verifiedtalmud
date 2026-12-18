import VerifiedTalmud.Catalog
/-! 72b:4–5. Consider only the two classes of assets available to the dispossessed buyer in this baraita. Ignore priority among creditors and limits on amounts. Model the two explanations as alternative incentives to appease the owner. The contrast turns on a reason to ratify the document, without assuming that ratification succeeds. -/
namespace Talmud.TheBuyersTwoClaimsAndTheProspectOfRatification
open Catalog

def paragraph4 : List String := ["אלא", "הא", "דתניא", "לשבח", "קרקעות", "כיצד", "הרי", "שגזל", "שדה", "מחבירו", "ומכרה", "לאחר", "והשביחה", "והרי", "היא", "יוצאה", "מתחת", "ידו", "כשהוא", "גובה", "גובה", "את", "הקרן", "מנכסים", "משועבדים", "ושבח", "גובה", "מנכסים", "בני", "חורין", "נימא", "לא", "ניתן", "ליכתב"]
def paragraph5 : List String := ["הכי", "השתא", "התם", "אי", "למ\"ד", "ניחא", "ליה", "דלא", "ניקרייה", "גזלנא", "אי", "למ\"ד", "ניחא", "ליה", "דליקום", "בהימנותיה", "מפייס", "ליה", "למריה", "ומוקים", "ליה", "לשטריה", "הכא", "לאברוחי", "מיניה", "קמכוין", "שטרא", "מקיים", "ליה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev claim1555 (principal free : Bool) := principal || free
abbrev ratify1555 (avoidLabel keepTrust evade : Bool) := (avoidLabel || keepTrust) && !evade

theorem textualCase (f : Bool) :
    ((words.drop 20).take 10 = ["גובה", "את", "הקרן", "מנכסים", "משועבדים", "ושבח", "גובה", "מנכסים", "בני", "חורין"]) ∧
    (claim1555 true f ≠ claim1555 false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a t : Bool) :
    ((words.drop 39).take 5 = ["ניחא", "ליה", "דלא", "ניקרייה", "גזלנא"] ∧
     (words.drop 46).take 4 = ["ניחא", "ליה", "דליקום", "בהימנותיה"] ∧
     (words.drop 56).take 4 = ["הכא", "לאברוחי", "מיניה", "קמכוין"]) ∧
    (ratify1555 a t false ≠ ratify1555 a t true ↔ a = true ∨ t = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

end Talmud.TheBuyersTwoClaimsAndTheProspectOfRatification
