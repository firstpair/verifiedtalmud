import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 10a:2–3. Both clauses use first and last in that order, assigning priority to the land of Israel in this baraita. Represent the analogy by a finite quantity. A positive initial share no larger than the whole leaves a strictly smaller balance. This models the image alone. -/
namespace Talmud.PriorityInCreationAndRainfall
open Catalog

def paragraph2 : List String := ["ת\"ר", "א\"י", "נבראת", "תחילה", "וכל", "העולם", "כולו", "נברא", "לבסוף", "שנאמר", "(משלי", "ח,", "כו)", "עד", "לא", "עשה", "ארץ", "וחוצות", "א\"י", "משקה", "אותה", "הקב\"ה", "בעצמו", "וכל", "העולם", "כולו", "ע\"י", "שליח", "שנאמר", "(איוב", "ה,", "י)", "הנותן", "מטר", "על", "פני", "ארץ", "ושולח", "מים", "על", "פני", "חוצות"]
def paragraph3 : List String := ["א\"י", "שותה", "מי", "גשמים", "וכל", "העולם", "כולו", "מתמצית", "שנאמר", "הנותן", "מטר", "על", "פני", "ארץ", "וגו'", "א\"י", "שותה", "תחילה", "וכל", "העולם", "כולו", "לבסוף", "שנאמר", "הנותן", "מטר", "על", "פני", "ארץ", "וגו'", "משל", "לאדם", "שמגבל", "את", "הגבינה", "נוטל", "את", "האוכל", "ומניח", "את", "הפסולת"]

def words : List String := paragraph2 ++ paragraph3
abbrev order149 (p : List String) := (p.filter (fun s => s == "תחילה" || s == "לבסוף"))


def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((paragraph2.drop 29).take 1 = ["(איוב"]) else
  false

theorem textualCase  :
    (participant «book-of-job» = true) ∧
    (((words.drop 1).take 8 = ["א\"י", "נבראת", "תחילה", "וכל", "העולם", "כולו", "נברא", "לבסוף"] ∧
     (words.drop 57).take 7 = ["א\"י", "שותה", "תחילה", "וכל", "העולם", "כולו", "לבסוף"]) ∧
    (order149 paragraph2 = ["תחילה","לבסוף"] ∧ order149 paragraph3 = order149 paragraph2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (first total : Nat) :
    (participant «book-of-job» = true) ∧
    (((words.drop 42).take 8 = ["א\"י", "שותה", "מי", "גשמים", "וכל", "העולם", "כולו", "מתמצית"] ∧
     (words.drop 76).take 6 = ["נוטל", "את", "האוכל", "ומניח", "את", "הפסולת"]) ∧
    (0 < first → first ≤ total → total - first < total ∧ first + (total - first) = total)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PriorityInCreationAndRainfall
