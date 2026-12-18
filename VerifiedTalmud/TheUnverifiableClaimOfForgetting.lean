import VerifiedTalmud.Catalog
import VerifiedTalmud.TrustworthyMenAtJerusalemsDownfall
/-! 14a:17. This is the objection to Rav Ketina’s argument from Isaiah in 14a:15–16. The test is a demand to recite. A claim of past learning followed by forgetting can evade that demand even if a claim of current knowledge would fail. The answer points to an unqualified denial of study despite an available excuse. Check the earlier gloss denying knowledge of Scripture, Mishna and Gemara, without claiming that every refusal proves honesty. -/
namespace Talmud.TheUnverifiableClaimOfForgetting
open Catalog

def words : List String := ["ודלמא", "שאני", "התם", "דאי", "אמר", "להו", "גמירנא", "אמרי", "ליה", "אימא", "לן", "הוה", "ליה", "למימר", "גמר", "ושכח", "מאי", "לא", "אהיה", "חובש", "לא", "אהיה", "חובש", "כלל"]

abbrev exposed1511 (claim forgot canAnswer : Bool) := claim && !forgot && !canAnswer
abbrev healer1511 := Talmud.TrustworthyMenAtJerusalemsDownfall.paragraph16
def inPassage (p : Person) : Bool := [«rav-ketina»,«isaiah»].contains p

theorem textualCase (c : Bool) :
    (inPassage «rav-ketina» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 3).take 8 = ["דאי", "אמר", "להו", "גמירנא", "אמרי", "ליה", "אימא", "לן"] ∧
     (words.drop 11).take 5 = ["הוה", "ליה", "למימר", "גמר", "ושכח"]) ∧
    (exposed1511 true false c ≠ exposed1511 true true c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-ketina» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 16).take 8 = ["מאי", "לא", "אהיה", "חובש", "לא", "אהיה", "חובש", "כלל"]) ∧
    (healer1511.drop (healer1511.length - 6) = ["לא","מקרא","ולא","משנה","ולא","גמרא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheUnverifiableClaimOfForgetting
