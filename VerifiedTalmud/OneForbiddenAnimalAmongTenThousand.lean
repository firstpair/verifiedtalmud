import VerifiedTalmud.Catalog
/-! 71b:7–9. Following the aligned translation, count ten thousand otherwise eligible offerings plus one prohibited animal. Track exclusion from the altar only. The question of mandatory disposition is separate. -/
namespace Talmud.OneForbiddenAnimalAmongTenThousand
open Catalog

def paragraph7 : List String := ["גמ׳", "מאי", "אפי'"]
def paragraph8 : List String := ["ה\"ק", "כל", "הזבחים", "שנתערבו", "בהן", "חטאות", "המתות", "או", "שור", "הנסקל", "אפילו", "אחד", "בריבוא", "ימותו", "כולן"]
def paragraph9 : List String := ["תנינא", "חדא", "זימנא", "כל", "האסורין", "לגבי", "מזבח", "אוסרין", "בכל", "שהן", "הרובע", "והנרבע"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev barred (ordinary forbidden : Nat) := if forbidden = 0 then 0 else ordinary + forbidden

theorem textualCase  :
    ((words.drop 4).take 14 = ["כל", "הזבחים", "שנתערבו", "בהן", "חטאות", "המתות", "או", "שור", "הנסקל", "אפילו", "אחד", "בריבוא", "ימותו", "כולן"]) ∧
    (barred 10000 1 = 10001) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n k : Nat) :
    ((words.drop 21).take 7 = ["כל", "האסורין", "לגבי", "מזבח", "אוסרין", "בכל", "שהן"]) ∧
    (barred n (k+1) = n + (k+1)) := by
  refine ⟨by decide, ?_⟩
  simp [barred]

end Talmud.OneForbiddenAnimalAmongTenThousand
