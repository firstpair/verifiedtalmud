import VerifiedTalmud.Catalog
/-! 42b:10. The bailee pointed to his own pile and the brewer chose the other of exactly two piles. Reverse both the instruction and compliance. The two histories give the same pile. Rav Amram’s question of liability stays open. -/
namespace Talmud.TheBrewerAndTwoPilesOfHops
open Catalog

def words : List String := ["ההוא", "גברא", "דאפקיד", "כשותא", "גבי", "חבריה", "הוה", "ליה", "לדידיה", "נמי", "כריא", "דכשותא", "א\"ל", "לסרסיה", "מהאי", "רמי", "אזל", "רמא", "מאידך", "אמר", "רב", "עמרם", "היכי", "נדיינו", "דייני", "להאי", "דינא"]

abbrev usedDeposit (pointedDeposit switched : Bool) := xor pointedDeposit switched

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 20).take 2 = ["רב", "עמרם"]) else
  false

theorem textualCase  :
    (inPassage «rav-amram» = true ∧
     (words.drop 2).take 4 = ["דאפקיד", "כשותא", "גבי", "חבריה"] ∧
     (words.drop 14).take 5 = ["מהאי", "רמי", "אזל", "רמא", "מאידך"]) ∧
    (usedDeposit false true = true ∧ usedDeposit false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p s : Bool) :
    (inPassage «rav-amram» = true ∧
     (words.drop 14).take 5 = ["מהאי", "רמי", "אזל", "רמא", "מאידך"] ∧
     (words.drop 19).take 8 = ["אמר", "רב", "עמרם", "היכי", "נדיינו", "דייני", "להאי", "דינא"]) ∧
    (usedDeposit p s = usedDeposit (!p) (!s)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.TheBrewerAndTwoPilesOfHops
