import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 43b:8. TRANSMISSION Compare Hanina’s three and the five transmitted from Elazar son of Shimon. -/
namespace Talmud.AchanCounts
open Catalog

def count (source subject era : Person) :=
  if subject ≠ «achan» then 0 else
  if era = «joshua» then 1 else
  if era = «moses» then (if source = «rabbi-chanina-b-chama» then 2 else 4) else 0

def attribution8 : List String := ["אמר", "רב", "אסי", "אמר", "רבי", "חנינא", "מלמד", "שמעל", "עכן", "בשלשה", "חרמים", "שנים", "בימי", "משה", "ואחד", "בימי", "יהושע", "שנאמר", "כזאת", "וכזאת", "עשיתי", "רבי", "יוחנן", "אמר", "משום", "ר'", "אלעזר", "בר'", "שמעון", "חמשה", "ארבעה", "בימי", "משה", "ואחד", "בימי", "יהושע", "שנאמר", "אנכי", "חטאתי", "וכזאת", "וכזאת", "עשיתי"]

def participant (p : Person) : Bool :=
  if p = «rav-assi» then decide ((attribution8.drop 1).take 2 = ["רב", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution8.drop 21).take 2 = ["רבי", "יוחנן"]) else
  if p = «joshua» then decide ((attribution8.drop 15).take 4 = ["בימי", "יהושע", "שנאמר", "כזאת"]) else
  false

theorem whereDiffers (p : Person) :
    (participant «rav-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «joshua» = true) ∧
    (count «rabbi-chanina-b-chama» «achan» p ≠ count «rabbi-elazar-b-shimon» «achan» p ↔ p = «moses») := by
  refine ⟨by decide, ?_⟩
  by_cases a : p = «moses»
  · subst p; decide
  · simp [count,a]

theorem totals :
    (participant «rav-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «joshua» = true) ∧
    (count «rabbi-chanina-b-chama» «achan» «moses» + count «rabbi-chanina-b-chama» «achan» «joshua» = 3 ∧
    count «rabbi-elazar-b-shimon» «achan» «moses» + count «rabbi-elazar-b-shimon» «achan» «joshua» = 5 ∧
    count «rabbi-elazar-b-shimon» «achan» «moses» = 2 * count «rabbi-chanina-b-chama» «achan» «moses») := by
  refine ⟨by decide, ?_⟩
  decide

theorem shared : (participant «rav-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «joshua» = true) ∧
    (count «rabbi-chanina-b-chama» «achan» «joshua» = 1 ∧ count «rabbi-elazar-b-shimon» «achan» «joshua» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AchanCounts
