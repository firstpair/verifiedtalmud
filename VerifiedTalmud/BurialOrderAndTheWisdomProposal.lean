import VerifiedTalmud.Catalog
/-! 16b:17. Preserve the verse order and distinguish the two names. Assume the objection expects Jacob first under the proposed rule. The alternative simply retains the verse order. -/
namespace Talmud.BurialOrderAndTheWisdomProposal
open Catalog

def words : List String := ["ודילמא", "דרך", "חכמתן", "קא", "חשיב", "להו", "אלא", "מעתה", "(בראשית", "לה,", "כט)", "ויקברו", "אותו", "עשו", "ויעקב", "בניו", "מאי", "טעמא", "לא", "חשיב", "להו", "דרך", "חכמתן", "אלא", "מדאקדמיה", "אדבורי", "אדבריה", "ומדאדבריה", "שמע", "מינה", "תשובה", "עבד", "בימיו"]

abbrev recorded := [«esau», «jacob»]
abbrev predicted (wisdom : Bool) := if wisdom then [«jacob», «esau»] else recorded

def inPassage (p : Person) : Bool :=
  if p = «esau» then decide ((words.drop 13).take 1 = ["עשו"]) else
  if p = «jacob» then decide ((words.drop 14).take 1 = ["ויעקב"]) else
  false

theorem textualCase  :
    (inPassage «esau» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 11).take 5 = ["ויקברו", "אותו", "עשו", "ויעקב", "בניו"]) ∧
    (recorded.head? = some «esau» ∧ recorded.getLast? = some «jacob» ∧ «esau» ≠ «jacob») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «esau» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 0).take 6 = ["ודילמא", "דרך", "חכמתן", "קא", "חשיב", "להו"] ∧
     (words.drop 16).take 7 = ["מאי", "טעמא", "לא", "חשיב", "להו", "דרך", "חכמתן"]) ∧
    (predicted w = recorded ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BurialOrderAndTheWisdomProposal
