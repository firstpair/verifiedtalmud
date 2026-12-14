import VerifiedTalmud.Catalog
/-! 54b:5. The first flag treats the property as ownerless like the wilderness once the gentile has been paid. The second says the claimant took hold of it. The other man dug a little, which is taking hold. Rav Huna had bought it but had not yet taken hold. -/
namespace Talmud.BoughtFromAGentile
open Catalog

def words : List String := ["רב", "הונא", "זבן", "ארעא", "מעובד", "כוכבים", "אתא", "ישראל", "אחר", "רפיק", "בה", "פורתא", "אתא", "לקמיה", "דרב", "נחמן", "אוקמה", "בידיה", "אמר", "ליה", "מאי", "דעתיך", "דאמר", "שמואל", "נכסי", "עובד", "כוכבים", "הרי", "הן", "כמדבר", "וכל", "המחזיק", "בהם", "זכה"]

abbrev acquires (ownerless tookHold : Bool) := ownerless && tookHold

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 3 = ["רב", "הונא", "זבן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 14).take 2 = ["דרב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 2 = ["דאמר", "שמואל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 6 = ["נכסי", "עובד", "כוכבים", "הרי", "הן", "כמדבר"]) ∧
    (acquires true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 9 = ["רפיק", "בה", "פורתא", "אתא", "לקמיה", "דרב", "נחמן", "אוקמה", "בידיה"]) ∧
    (acquires true true = true ∧ acquires o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BoughtFromAGentile
