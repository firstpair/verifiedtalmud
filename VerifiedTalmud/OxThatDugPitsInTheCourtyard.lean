import VerifiedTalmud.Catalog
/-! 48a:11–12. The first flag marks entry without permission, the second damage to the courtyard. Rava rules that the ox’s owner pays for the damage to the courtyard, while the courtyard owner answers for damage caused by the pits. The first flag marks that he could have filled the pit, the second that he filled it. Although the verse speaks of a man who digs a pit, a courtyard owner who should have filled the pit and did not is treated as if he dug it. -/
namespace Talmud.OxThatDugPitsInTheCourtyard
open Catalog

def paragraph11 : List String := ["הכניס", "שורו", "לחצר", "בעל", "הבית:", "אמר", "רבא", "הכניס", "שורו", "לחצר", "בעל", "הבית", "שלא", "ברשות", "וחפר", "בה", "בורות", "שיחין", "ומערות", "בעל", "השור", "חייב", "בנזקי", "חצר", "ובעל", "חצר", "חייב", "בנזקי", "הבור"]
def paragraph12 : List String := ["אף", "על", "גב", "דאמר", "מר", "(שמות", "כא,", "לג)", "כי", "יכרה", "איש", "בור", "ולא", "שור", "בור", "הכא", "כיון", "דאית", "ליה", "להאיך", "למלוייה", "ולא", "קא", "מלייה", "כמאן", "דכרייה", "דמי"]

def words : List String := paragraph11 ++ paragraph12
abbrev oxOwnerLiable (withoutPermission courtyardDamage : Bool) := withoutPermission && courtyardDamage
abbrev countsAsDigger (couldFill filled : Bool) := couldFill && !filled

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (c p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 19).take 10 = ["בעל", "השור", "חייב", "בנזקי", "חצר", "ובעל", "חצר", "חייב", "בנזקי", "הבור"]) ∧
    (oxOwnerLiable true true = true ∧ oxOwnerLiable false c = false ∧ oxOwnerLiable p false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 53).take 3 = ["כמאן", "דכרייה", "דמי"]) ∧
    (countsAsDigger true false = true ∧ countsAsDigger true true = false ∧ countsAsDigger false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OxThatDugPitsInTheCourtyard
