import VerifiedTalmud.Catalog
import VerifiedTalmud.OrderOfDeathsAndTheOath
/-! 48a:7. After the opening word both citations agree. For distinct times the earlier argument identifies the heirs’ case by the absence of an oath owed by the lender. The two sequences cover precisely the pairs of distinct times. The earlier lemma accounts for the remaining boundary without imposing a ruling there. -/
namespace Talmud.OathHeirsParallelInShevuot
open Catalog

def words : List String := ["רב", "ושמואל", "דאמרי", "תרוייהו", "לא", "שנו", "אלא", "שמת", "מלוה", "בחיי", "לוה", "אבל", "מת", "לוה", "בחיי", "מלוה", "כבר", "נתחייב", "מלוה", "לבני", "לוה", "שבועה", "ואין", "אדם", "מוריש", "שבועה", "לבניו"]

open OrderOfDeathsAndTheOath

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["ושמואל"]) else
  false

theorem textualCase (l d : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 7 = ["לא", "שנו", "אלא", "שמת", "מלוה", "בחיי", "לוה"]) ∧
    (words.drop 1 = OrderOfDeathsAndTheOath.words.drop 1 ∧ (l ≠ d → (heirsCase l d ↔ ¬ swornClaimRequired l d))) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, (OrderOfDeathsAndTheOath.textualCase l d).2⟩

theorem consequence (l d : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 5 = ["ואין", "אדם", "מוריש", "שבועה", "לבניו"]) ∧
    ((heirsCase l d ∨ swornClaimRequired l d) ↔ l ≠ d) := by
  refine ⟨by decide, ?_⟩
  have h := (OrderOfDeathsAndTheOath.consequence l d).2
  constructor
  · intro h1 he
    obtain ⟨ha,hb⟩ := h.mpr he
    exact h1.elim ha hb
  · intro hne
    by_cases ha : heirsCase l d
    · exact Or.inl ha
    · exact Or.inr (Classical.byContradiction fun hb => hne (h.mp ⟨ha,hb⟩))

end Talmud.OathHeirsParallelInShevuot
