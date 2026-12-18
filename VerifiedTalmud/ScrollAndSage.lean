import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 22b:2–3. COUNT Rava describes the subtraction from forty. Judah retains the full count. -/
namespace Talmud.ScrollAndSage
open Catalog

def count (p : Person) := if p = «rabbi-yehudah-b-ilai» then 40 else if p = «rava» then 40-1 else 0

def attribution3 : List String := ["רבי", "יהודה", "אומר", "ארבעים", "שלימות", "וכו'", "[בין", "כתפיו]:", "אמר", "ר'", "יצחק", "מאי", "טעמא", "דרבי", "יהודה", "דכתיב", "(זכריה", "יג,", "ו)", "מה", "המכות", "האלה", "בין", "ידיך", "ואמר", "אשר", "הכתי", "בית", "מאהבי", "ורבנן", "ההוא", "בתינוקות", "של", "בית", "רבן", "הוא", "דכתיב:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((attribution3.drop 8).take 3 = ["אמר", "ר'", "יצחק"]) else
  false

theorem gap : (participant «rabbi-yitzhak» = true) ∧
    (count «rabbi-yehudah-b-ilai» = count «rava» + 1 ∧ count «rava» % 3 = 0 ∧ count «rabbi-yehudah-b-ilai» % 3 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem closest (n : Nat) :
    (participant «rabbi-yitzhak» = true) ∧
    ((n < count «rabbi-yehudah-b-ilai» ∧ ∀ k, k < count «rabbi-yehudah-b-ilai» → k ≤ n) ↔ n = count «rava») := by
  refine ⟨by decide, ?_⟩
  change (n < 40 ∧ ∀ k, k < 40 → k ≤ n) ↔ n = 39
  constructor
  · rintro ⟨a,b⟩; have := b 39 (by decide); omega
  · rintro rfl; exact ⟨by decide,by intros; omega⟩

end Talmud.ScrollAndSage
