import VerifiedTalmud.Catalog
/-! 33a:1–2. Side 0 is acquittal, 1 either side. Capital cases open with arguments for acquittal. The flag marks a judge who is an expert. The cited mishna says what he did stands and a non-expert pays from his own pocket, which the Gemara sets against the rule that monetary rulings are reversed. -/
namespace Talmud.ErringJudgeWhatIsDoneIsDone
open Catalog

def paragraph1 : List String := ["מיכן", "שפותחין", "בדיני", "נפשות", "תחלה", "לזכות:"]
def paragraph2 : List String := ["דיני", "ממונות", "מחזירין", "כו':", "ורמינהו", "דן", "את", "הדין", "זיכה", "את", "החייב", "חייב", "את", "הזכאי", "טימא", "את", "הטהור", "טיהר", "את", "הטמא", "מה", "שעשה", "עשוי", "וישלם", "מביתו"]

def words : List String := paragraph1 ++ paragraph2
abbrev openFor (capital : Bool) : Nat := if capital then 0 else 1
abbrev paysHimself (expert : Bool) : Bool := !expert

theorem textualCase  :
    ((words.drop 0).take 5 = ["מיכן", "שפותחין", "בדיני", "נפשות", "תחלה"]) ∧
    (openFor true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 5 = ["מה", "שעשה", "עשוי", "וישלם", "מביתו"]) ∧
    (paysHimself false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ErringJudgeWhatIsDoneIsDone
