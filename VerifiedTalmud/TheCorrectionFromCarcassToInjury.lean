import VerifiedTalmud.Catalog
/-! 48a:9. The aligned passage continues Yohanan the High Priest’s reform. Assume otherwise valid slaughter. The two flags represent absence of slaughter and a disqualifying injury despite slaughter. The text raises a possibility to explain the change to rings. With the injury unknown, the second classification varies while the first remains excluded. -/
namespace Talmud.TheCorrectionFromCarcassToInjury
open Catalog

def words : List String := ["במתניתא", "תנא", "שהיו", "חובטין", "אותו", "במקלות", "כדרך", "שעושין", "אותו", "לפני", "עבודת", "כוכבים", "אמר", "להם", "עד", "מתי", "אתם", "מאכילין", "נבילות", "למזבח", "נבילות", "הא", "שחיט", "להו", "אלא", "טריפות", "שמא", "ניקב", "קרום", "של", "מוח", "עמד", "והתקין", "להם", "טבעות", "בקרקע"]

abbrev objection1603 (slaughtered injured : Bool) := (!slaughtered, slaughtered && injured)
def inPassage (p : Person) : Bool := [«yochanan-the-high-priest»].contains p

theorem textualCase (i : Bool) :
    (inPassage «yochanan-the-high-priest» = true ∧
     (words.drop 20).take 6 = ["נבילות", "הא", "שחיט", "להו", "אלא", "טריפות"]) ∧
    (objection1603 true i = (false,true) ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «yochanan-the-high-priest» = true ∧
     (words.drop 24).take 7 = ["אלא", "טריפות", "שמא", "ניקב", "קרום", "של", "מוח"] ∧
     (words.drop 31).take 5 = ["עמד", "והתקין", "להם", "טבעות", "בקרקע"]) ∧
    ((objection1603 true i).1 = false ∧ (objection1603 true i).2 = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheCorrectionFromCarcassToInjury
