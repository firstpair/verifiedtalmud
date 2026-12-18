import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 62b:7. GENEALOGY Preserve the report’s distinction between Shephatiah son of Avital and the brother of David. No identification with other men named Shimei. -/
namespace Talmud.FamilyInquiry
open Catalog

def record : List String := ["רבי", "אתי", "משפטיה", "בן", "אביטל", "ורבי", "חייא", "אתי", "משמעי", "אחי", "דוד"]

def family (p : Person) : List String :=
  if p = «rabi» then (record.drop 2).take 3 else if p = «rabbi-chiyya» then record.drop 8 else []
def ancestorName (p : Person) : List String :=
  if p = «shephatiah» then ["משפטיה","בן","אביטל"] else []

def attribution7 : List String := ["רבי", "איעסק", "ליה", "לבריה", "בי", "רבי", "חייא", "כי", "מטא", "למיכתב", "כתובה", "נח", "נפשה", "דרביתא", "אמר", "רבי", "ח\"ו", "פסולא", "איכא", "יתיבו", "ועיינו", "במשפחות", "רבי", "אתי", "משפטיה", "בן", "אביטל", "ורבי", "חייא", "אתי", "משמעי", "אחי", "דוד"]

def participant (p : Person) : Bool :=
  if p = «abital» then decide ((attribution7.drop 26).take 1 = ["אביטל"]) else
  if p = «shimi-brother-of-david» then decide ((attribution7.drop 30).take 3 = ["משמעי", "אחי", "דוד"]) else
  if p = «shephatiah» then decide ((attribution7.drop 24).take 1 = ["משפטיה"]) else
  if p = «king-david» then decide ((attribution7.drop 32).take 1 = ["דוד"]) else
  false

theorem distinguish :
    (participant «abital» = true ∧
     participant «shimi-brother-of-david» = true ∧
     participant «shephatiah» = true ∧
     participant «king-david» = true) ∧
    (family «rabi» = ancestorName «shephatiah» ∧ family «rabbi-chiyya» ≠ ancestorName «shephatiah» ∧
    family «rabbi-chiyya» = ["משמעי","אחי","דוד"]) := by
  refine ⟨by decide, ?_⟩
  decide

def relation (p : Person) := if p = «king-david» then ["אחי","דוד"] else []
theorem brother :
    (participant «abital» = true ∧
     participant «shimi-brother-of-david» = true ∧
     participant «shephatiah» = true ∧
     participant «king-david» = true) ∧
    ((family «rabbi-chiyya»).drop 1 = relation «king-david» ∧ (family «rabi»).drop 1 ≠ relation «king-david») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FamilyInquiry
