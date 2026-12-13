import VerifiedTalmud.Catalog
/-! 47a:7. For deaths at distinct times, the heirs’ case admitted by Rav and Shmuel is exactly the sequence in which no oath to the debtor’s children had yet fallen on the lender. If neither chronological condition applies, the times coincide. The two sequences in this discussion alone do not settle simultaneous deaths. -/
namespace Talmud.OrderOfDeathsAndTheOath
open Catalog

def words : List String := ["ורב", "ושמואל", "דאמרי", "תרוייהו", "לא", "שנו", "אלא", "שמת", "מלוה", "בחיי", "לוה", "אבל", "מת", "לוה", "בחיי", "מלוה", "כבר", "נתחייב", "מלוה", "לבני", "לוה", "שבועה", "ואין", "אדם", "מוריש", "שבועה", "לבניו"]

def swornClaimRequired (lender debtor : Nat) := debtor < lender
def heirsCase (lender debtor : Nat) := lender < debtor

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["ושמואל"]) else
  false

theorem textualCase (l d : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 7 = ["לא", "שנו", "אלא", "שמת", "מלוה", "בחיי", "לוה"] ∧
     (words.drop 12).take 10 = ["מת", "לוה", "בחיי", "מלוה", "כבר", "נתחייב", "מלוה", "לבני", "לוה", "שבועה"]) ∧
    (l ≠ d → (heirsCase l d ↔ ¬ swornClaimRequired l d)) := by
  refine ⟨by decide, ?_⟩
  unfold heirsCase swornClaimRequired
  omega

theorem consequence (l d : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 5 = ["ואין", "אדם", "מוריש", "שבועה", "לבניו"]) ∧
    ((¬ heirsCase l d ∧ ¬ swornClaimRequired l d) ↔ l = d) := by
  refine ⟨by decide, ?_⟩
  unfold heirsCase swornClaimRequired
  omega

end Talmud.OrderOfDeathsAndTheOath
