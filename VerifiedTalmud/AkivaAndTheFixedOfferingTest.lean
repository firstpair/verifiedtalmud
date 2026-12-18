import VerifiedTalmud.Catalog
/-! 22b:7–8. Hold uncertainty and other requirements fixed. Compare the fixed-offering case with the sliding-scale case using only the distinction he transfers. The fixed-offering requirement excludes the sliding-scale class even if every remaining condition is met. -/
namespace Talmud.AkivaAndTheFixedOfferingTest
open Catalog

def paragraph7 : List String := ["ור'", "עקיבא", "סבר", "כי", "ילפינן", "מצות", "מצות", "מחטאת", "חלב", "להכי", "הוא", "דילפינן", "מה", "להלן", "בקבועה", "אף", "כאן", "בקבועה"]
def paragraph8 : List String := ["לאפוקי", "עולה", "ויורד", "דלא"]

def words : List String := paragraph7 ++ paragraph8
abbrev passes1411 (uncertain fixed other : Bool) := uncertain && fixed && other

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["ור'", "עקיבא"]) else
  false

theorem textualCase (u o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 6 = ["כי", "ילפינן", "מצות", "מצות", "מחטאת", "חלב"] ∧
     (words.drop 12).take 6 = ["מה", "להלן", "בקבועה", "אף", "כאן", "בקבועה"]) ∧
    (passes1411 u true o ≠ passes1411 u false o ↔ u = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 18).take 4 = ["לאפוקי", "עולה", "ויורד", "דלא"]) ∧
    (passes1411 true false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AkivaAndTheFixedOfferingTest
