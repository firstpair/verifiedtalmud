import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12a:10–11. The flag records that the killer has stood trial before the congregation. Rav’s ruling is aligned with this tanna. The model keeps the single condition named in the verse. -/
namespace Talmud.AvengerBeforeTrial
open Catalog

def paragraph10 : List String := ["אמר", "מר", "זוטרא", "בר", "טוביה", "אמר", "רב", "רוצח", "שיצא", "חוץ", "לתחום", "ומצאו", "גואל", "הדם", "והרגו", "נהרג", "עליו", "כמאן", "לא", "כר'", "יוסי", "הגלילי", "ולא", "כר\"ע"]
def paragraph11 : List String := ["הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "ר'", "אליעזר", "אומר", "(במדבר", "לה,", "יב)", "עד", "עמדו", "לפני", "העדה", "למשפט", "מה", "ת\"ל", "לפי", "שנאמר", "(במדבר", "לה,", "כז)", "ורצח", "גואל", "הדם", "את", "הרוצח", "יכול", "מיד", "ת\"ל", "עד", "עמדו", "לפני", "העדה", "למשפט"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayKill (stoodTrial : Bool) := stoodTrial

def inPassage (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 2).take 3 = ["זוטרא", "בר", "טוביה"]) else
  if p = «rav» then decide ((words.drop 5).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 20).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 31).take 1 = ["אליעזר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 6 = ["ומצאו", "גואל", "הדם", "והרגו", "נהרג", "עליו"]) ∧
    (mayKill t = false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 36).take 5 = ["עד", "עמדו", "לפני", "העדה", "למשפט"]) ∧
    (mayKill a = mayKill b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AvengerBeforeTrial
