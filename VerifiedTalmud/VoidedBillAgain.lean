import VerifiedTalmud.Catalog
/-! 32b:7–9. The flags record whether the ruling follows Rav Naḥman and whether the bill was voided. Rav Naḥman says he may, and the halakha follows him; Rav Sheshet says he may not. The flags record whether the retraction is of the same kind as what it undoes and whether it reaches only the agency. Speech can undo speech, but voiding the agent does not void the bill itself. -/
namespace Talmud.VoidedBillAgain
open Catalog

def paragraph7 : List String := ["חוזר", "ומגרש", "בו", "או", "אינו", "חוזר", "ומגרש", "בו", "רב", "נחמן", "אמר", "חוזר", "ומגרש", "בו", "ורב", "ששת", "אמר", "אינו", "חוזר", "ומגרש", "בו", "והלכתא", "כוותיה", "דרב", "נחמן"]
def paragraph8 : List String := ["איני", "והא", "קי\"ל", "הלכתא", "כוותיה", "דר'", "יוחנן", "דאמר", "חוזרת"]
def paragraph9 : List String := ["הכי", "השתא", "התם", "דיבור", "ודיבור", "הוא", "אתי", "דיבור", "ומבטל", "דיבור", "והכא", "נהי", "דבטליה", "לשליחותא", "דשליח", "גיטא", "גופיה", "מי", "קא", "בטיל:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev reusable (nahmanView voided : Bool) := nahmanView || !voided
abbrev cancels (sameMedium targetIsAgencyOnly : Bool) := sameMedium && !targetIsAgencyOnly

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 8).take 3 = ["רב", "נחמן", "אמר"]) else
  if p = «rav-sheshet» then decide ((words.drop 14).take 2 = ["ורב", "ששת"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 1 = ["יוחנן"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 4 = ["והלכתא", "כוותיה", "דרב", "נחמן"]) ∧
    (reusable true v = true ∧ reusable false v = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 4 = ["אתי", "דיבור", "ומבטל", "דיבור"]) ∧
    (cancels s a = true ↔ s = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.VoidedBillAgain
