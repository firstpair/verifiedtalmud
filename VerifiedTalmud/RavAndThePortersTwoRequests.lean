import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 83a:10. The first instruction restores the porters’ cloaks. The employer is spelled Rabba bar bar Ḥanan here and is left distinct from the catalog spelling Ḥana. After the porters plead poverty and a full day of work, Rav directs payment as well. The list records instructions and makes no claim of subsequent payment. -/
namespace Talmud.RavAndThePortersTwoRequests
open Catalog

def words : List String := ["רבה", "בר", "בר", "חנן", "תברו", "ליה", "הנהו", "שקולאי", "חביתא", "דחמרא", "שקל", "לגלימייהו", "אתו", "אמרו", "לרב", "אמר", "ליה", "הב", "להו", "גלימייהו", "אמר", "ליה", "דינא", "הכי", "אמר", "ליה", "אין", "(משלי", "ב,", "כ)", "למען", "תלך", "בדרך", "טובים", "יהיב", "להו", "גלימייהו", "אמרו", "ליה", "עניי", "אנן", "וטרחינן", "כולה", "יומא", "וכפינן", "ולית", "לן", "מידי", "אמר", "ליה", "זיל", "הב", "אגרייהו", "א\"ל", "דינא", "הכי", "אמר", "ליה", "אין", "(משלי", "ב,", "כ)", "וארחות", "צדיקים", "תשמור"]

inductive Order where | returnCloaks | payWages deriving DecidableEq
abbrev instructions := [Order.returnCloaks, .payWages]

def inPassage (p : Person) : Bool :=
  if p = «rabba-bar-bar-hanan» then decide ((words.drop 0).take 4 = ["רבה", "בר", "בר", "חנן"]) else
  if p = «rav» then decide ((words.drop 14).take 1 = ["לרב"]) else
  false

theorem textualCase  :
    (inPassage «rabba-bar-bar-hanan» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 3 = ["הב", "להו", "גלימייהו"] ∧
     (words.drop 30).take 4 = ["למען", "תלך", "בדרך", "טובים"]) ∧
    (instructions.head? = some .returnCloaks) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabba-bar-bar-hanan» = true ∧
     inPassage «rav» = true ∧
     (words.drop 39).take 5 = ["עניי", "אנן", "וטרחינן", "כולה", "יומא"] ∧
     (words.drop 50).take 3 = ["זיל", "הב", "אגרייהו"]) ∧
    (instructions.drop 1 = [.payWages] ∧ Order.payWages ∉ instructions.take 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAndThePortersTwoRequests
