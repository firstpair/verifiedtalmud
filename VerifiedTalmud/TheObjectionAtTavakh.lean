import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 33b:10. Rav Pappa removes the concern about the clothes of an unlearned person by assuming a ḥaver. Rav Shmuel at Tavakh objects that the specific suspicion in this mishna would then lose its footing as well. In Rav Shimi bar Ashi’s alternative, immersion removes the ordinary ground while leaving a separate doubt about recent conduct. Require the original subject to remain outside the ḥaver category. -/
namespace Talmud.TheObjectionAtTavakh
open Catalog

def words : List String := ["כותי", "חבר", "בועל", "נדה", "משוית", "ליה"]

def context33bp6 : List String := ["ואין", "חייבין", "עליהן", "על", "ביאת", "מקדש", "וכו'", "רב", "פפא", "איקלע", "לתואך", "אמר", "אי", "איכא", "צורבא", "מרבנן", "הכא", "איזיל", "אקבל", "אפיה", "אמרה", "ליה", "ההיא", "סבתא", "איכא", "הכא", "צורבא", "מרבנן", "ורב", "שמואל", "שמיה", "ותני", "מתניתא", "יהא", "רעוא", "דתהוי", "כוותיה"]
def context33bp9 : List String := ["אמר", "רב", "פפא", "יהא", "רעוא", "דלתאכיל", "האי", "תורא", "לשלמא", "הכא", "במאי", "עסקינן", "בכותי", "חבר"]
def context33bp11 : List String := ["שבקיה", "ואתא", "לקמיה", "דרב", "שימי", "בר", "אשי", "אמר", "ליה", "מאי", "טעמא", "לא", "משנית", "ליה", "בכותי", "שטבל", "ועלה", "ודרס", "על", "בגדי", "חבר", "ואזלו", "בגדי", "חבר", "ונגעו", "בתרומה"]
def context33bp12 : List String := ["דאי", "משום", "טומאת", "עם", "הארץ", "הא", "טביל", "ליה", "ואי", "משום", "בועל", "נדה", "ספק", "בעל", "בקרוב", "ספק", "לא", "בעל", "בקרוב"]
def fits (careful immersed : Bool) := !careful && immersed
def ordinaryRisk (careful immersed : Bool) := !careful && !immersed
def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-at-tavakh» then decide ((context33bp6.drop 28).take 5 = ["ורב", "שמואל", "שמיה", "ותני", "מתניתא"]) else
  if p = «rav-pappa» then decide ((context33bp9.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav-shimi-b-ashi» then decide ((context33bp11.drop 3).take 4 = ["דרב", "שימי", "בר", "אשי"]) else
  false

theorem textualCase (immersed : Bool) :
    (inPassage «rav-shmuel-at-tavakh» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 6 = ["כותי", "חבר", "בועל", "נדה", "משוית", "ליה"]) ∧
    (((context33bp9.drop 9).take 5 = ["הכא", "במאי", "עסקינן", "בכותי", "חבר"]) ∧ (ordinaryRisk true immersed = false ∧ fits true immersed = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases immersed <;> decide

theorem consequence (c i : Bool) :
    (inPassage «rav-shmuel-at-tavakh» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 0).take 2 = ["כותי", "חבר"] ∧
     (words.drop 2).take 4 = ["בועל", "נדה", "משוית", "ליה"]) ∧
    (((context33bp11.drop 14).take 7 = ["בכותי", "שטבל", "ועלה", "ודרס", "על", "בגדי", "חבר"] ∧ (context33bp12.drop 0).take 8 = ["דאי", "משום", "טומאת", "עם", "הארץ", "הא", "טביל", "ליה"]) ∧ ((ordinaryRisk c i = false ∧ c = false) ↔ fits c i = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

end Talmud.TheObjectionAtTavakh
