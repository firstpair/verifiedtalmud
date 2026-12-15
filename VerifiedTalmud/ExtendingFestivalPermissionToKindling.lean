import VerifiedTalmud.Catalog
/-! 12b:1–3. Limit the model to the disputed extension from food preparation. False represents the position attributed to Beit Shammai. Transfer the permission for the disputed nonfood use from carrying to kindling. -/
namespace Talmud.ExtendingFestivalPermissionToKindling
open Catalog

def paragraph1 : List String := ["משום", "הבערה"]
def paragraph2 : List String := ["א\"ל", "פוק", "תני", "לברא", "הבערה", "ובשול", "אינה", "משנה", "ואם", "תמצא", "לומר", "משנה", "בית", "שמאי", "היא", "דאמרי", "לא", "אמרינן", "מתוך", "שהותרה", "הוצאה", "לצורך", "הותרה", "נמי", "שלא", "לצורך", "ה\"נ", "לא", "אמרינן", "מתוך", "שהותרה", "הבערה", "לצורך", "הותרה", "נמי", "שלא", "לצורך"]
def paragraph3 : List String := ["דאי", "בית", "הלל", "כיון", "דאמרי", "מתוך", "שהותרה", "הוצאה", "לצורך", "הותרה", "נמי", "שלא", "לצורך", "הכא", "נמי", "מתוך", "שהותרה", "הבערה", "לצורך", "הותרה", "נמי", "שלא", "לצורך:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev festivalUse (food extensionRule : Bool) := food || extensionRule
abbrev kindling (food school : Bool) := festivalUse food (festivalUse false school)

theorem textualCase (f : Bool) :
    ((words.drop 14).take 14 = ["בית", "שמאי", "היא", "דאמרי", "לא", "אמרינן", "מתוך", "שהותרה", "הוצאה", "לצורך", "הותרה", "נמי", "שלא", "לצורך"]) ∧
    (kindling f false = f ∧ festivalUse f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 39).take 3 = ["דאי", "בית", "הלל"] ∧
     (words.drop 52).take 10 = ["הכא", "נמי", "מתוך", "שהותרה", "הבערה", "לצורך", "הותרה", "נמי", "שלא", "לצורך:"]) ∧
    (kindling f true ≠ kindling f false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ExtendingFestivalPermissionToKindling
