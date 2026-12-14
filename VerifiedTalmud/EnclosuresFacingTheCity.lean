import VerifiedTalmud.Catalog
/-! 68b:7–8. The first flag says the item is an enclosure, the second that its opening faces the city. The contradiction between the two baraitot is resolved by the direction of the opening: enclosures opening inward are sold, those opening outward are not. The first flag says the woods face the city, the second that they lie at a distance from it. After the emendation “set apart from it,” the woods excluded from the sale are those at a distance, so woods are sold only when they face the city and are not distant. -/
namespace Talmud.EnclosuresFacingTheCity
open Catalog

def paragraph7 : List String := ["ולא", "ביברין", "של", "חיה", "ושל", "עופות", "ושל", "דגים:", "ורמינהי", "היו", "לה", "בנות", "אין", "נמכרות", "עמה", "היה", "לה", "חלק", "אחד", "בים", "וחלק", "אחד", "ביבשה", "ביברים", "של", "חיה", "ושל", "עופות", "ושל", "דגים", "הרי", "אלו", "נמכרים", "עמה"]
def paragraph8 : List String := ["לא", "קשיא", "הא", "דנגיח", "קאיהי", "לגו", "והא", "דנגיח", "קאיהי", "לבר", "והא", "קא", "תני", "ולא", "את", "חורשין", "המוקצין", "לה", "אימא", "המוקצין", "הימנה:"]

def words : List String := paragraph7 ++ paragraph8
abbrev soldWithCity (enclosure facesInward : Bool) := !enclosure || facesInward
abbrev woodsSold (facesCity distant : Bool) := facesCity && !distant

theorem textualCase (e f : Bool) :
    ((words.drop 30).take 4 = ["הרי", "אלו", "נמכרים", "עמה"]) ∧
    (soldWithCity e f = false ↔ e = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

theorem consequence (f d : Bool) :
    ((words.drop 47).take 7 = ["ולא", "את", "חורשין", "המוקצין", "לה", "אימא", "המוקצין"]) ∧
    (woodsSold f d = true ↔ f = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

end Talmud.EnclosuresFacingTheCity
