import VerifiedTalmud.Catalog
/-! 62b:7. GENEALOGY Preserve the report’s distinction between Shephatiah son of Avital and the brother of David. No identification with other men named Shimei. -/
namespace Talmud.FamilyInquiry
open Catalog

def record : List String := ["רבי", "אתי", "משפטיה", "בן", "אביטל", "ורבי", "חייא", "אתי", "משמעי", "אחי", "דוד"]

def family (p : Person) : List String :=
  if p = «rabi» then (record.drop 2).take 3 else if p = «rabbi-chiyya» then record.drop 8 else []
def ancestorName (p : Person) : List String :=
  if p = «shephatiah» then ["משפטיה","בן","אביטל"] else []

theorem distinguish :
    family «rabi» = ancestorName «shephatiah» ∧ family «rabbi-chiyya» ≠ ancestorName «shephatiah» ∧
    family «rabbi-chiyya» = ["משמעי","אחי","דוד"] := by decide

def relation (p : Person) := if p = «king-david» then ["אחי","דוד"] else []
theorem brother :
    (family «rabbi-chiyya»).drop 1 = relation «king-david» ∧ (family «rabi»).drop 1 ≠ relation «king-david» := by decide

end Talmud.FamilyInquiry
