import VerifiedTalmud.Catalog
/-! 6a:1. Rabbi Ila transmits Rabbi Yohanan’s distinction at 6a:2. Apply the qualification at 6a:3 for an individually identifiable gift. Reason backward from rejection in Rabbi Yohanan’s account. An identifiable item cannot distinguish the stages. -/
namespace Talmud.TheTwoTempleGiftReports
open Catalog

def words : List String := ["תנא", "חדא", "עובד", "כוכבים", "שהתנדב", "נדבה", "לבדק", "הבית", "מקבלים", "הימנו", "ותניא", "אידך", "אין", "מקבלין"]

def context6ap2 : List String := ["א\"ר", "אילא", "א\"ר", "יוחנן", "לא", "קשיא", "הא", "בתחילה", "הא", "בסוף"]
abbrev accept2111 (later identifiable : Bool) := later && !identifiable
def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((context6ap2.drop 0).take 2 = ["א\"ר", "אילא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context6ap2.drop 2).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 6 = ["מקבלים", "הימנו", "ותניא", "אידך", "אין", "מקבלין"]) ∧
    (accept2111 true i ≠ accept2111 false i ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["עובד", "כוכבים", "שהתנדב", "נדבה", "לבדק", "הבית"] ∧
     (words.drop 10).take 4 = ["ותניא", "אידך", "אין", "מקבלין"]) ∧
    ((∀ l, accept2111 l i = false) ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheTwoTempleGiftReports
