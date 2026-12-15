import VerifiedTalmud.Catalog
/-! 26a:9–11. The first flag marks that the burnt offering was named first, the second a rule that a sin offering mixed with other sanctity is sacrificed. Under that rule the animal would be offered whatever came first. The flags are as before. There is no such mixed rule; Rabbi Meir follows the first statement, so if the sin offering was named first the animal is not offered. -/
namespace Talmud.FirstStatementOrMixedSinOffering
open Catalog

def paragraph9 : List String := ["שוין", "מני", "ר\"מ", "פשיטא"]
def paragraph10 : List String := ["מהו", "דתימא", "אי", "לאו", "דאשמעינן", "הוה", "אמינא", "טעמא", "דר\"מ", "לאו", "משום", "תפוס", "לשון", "ראשון", "אלא", "היינו", "טעמא", "חטאת", "מעורבת", "קריבה"]
def paragraph11 : List String := ["ואפילו", "כי", "אמר", "חציה", "חטאת", "והדר", "אמר", "חציה", "עולה", "קריבה", "קמ\"ל", "דלא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev sacrificed (firstIsBurnt mixedRule : Bool) : Bool := firstIsBurnt || mixedRule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 6 = ["אלא", "היינו", "טעמא", "חטאת", "מעורבת", "קריבה"]) ∧
    (sacrificed f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 34).take 2 = ["קמ\"ל", "דלא"]) ∧
    (sacrificed f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FirstStatementOrMixedSinOffering
