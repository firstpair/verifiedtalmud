import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 52a:19. In Rav Kahana and Rav Asi’s question to Rav about two ribs, the objection counts only an overt outburst as anger. Kahana’s generation is left open. The response treats the sharp description of a severed animal as the expression of anger itself. The distinction matters in the absence of an overt outburst. -/
namespace Talmud.RebukeAsEvidenceOfAnger
open Catalog

def words : List String := ["והא", "קא", "אמרי", "ליה", "ולא", "רתח", "כיון", "דקאמר", "להו", "גיסטרא", "קאמריתו", "היינו", "ריתחיה"]

def context52ap8 : List String := ["אמר", "רב", "נעקרה", "צלע", "וחוליא", "עמה", "טרפה", "אמרי", "ליה", "רב", "כהנא", "ורב", "אסי", "לרב", "נעקרה", "צלע", "מכאן", "וצלע", "מכאן", "וחוליא", "קיימת", "מהו", "אמר", "להו", "גיסטרא", "קאמריתו"]
def context52ap18 : List String := ["סברי", "אם", "כן", "מירתח", "קא", "רתח", "חדא", "טרפה", "תרתי", "מיבעיא"]
def angryReply (countRebuke overt rebuke : Bool) := overt || (countRebuke && rebuke)
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context52ap8.drop 0).take 2 = ["אמר", "רב"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context52ap8.drop 9).take 2 = ["רב", "כהנא"]) else
  if p = «rav-assi» then decide ((context52ap8.drop 11).take 2 = ["ורב", "אסי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 0).take 6 = ["והא", "קא", "אמרי", "ליה", "ולא", "רתח"]) ∧
    (((context52ap18.drop 0).take 10 = ["סברי", "אם", "כן", "מירתח", "קא", "רתח", "חדא", "טרפה", "תרתי", "מיבעיא"]) ∧ (angryReply false false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (overt r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 6).take 7 = ["כיון", "דקאמר", "להו", "גיסטרא", "קאמריתו", "היינו", "ריתחיה"]) ∧
    (((context52ap18.drop 0).take 10 = ["סברי", "אם", "כן", "מירתח", "קא", "רתח", "חדא", "טרפה", "תרתי", "מיבעיא"]) ∧ (angryReply true overt r ≠ angryReply false overt r ↔ overt = false ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases overt <;> cases r <;> decide

end Talmud.RebukeAsEvidenceOfAnger
