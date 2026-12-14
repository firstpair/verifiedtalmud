import VerifiedTalmud.Catalog
/-! 149a:14. Measure, weight, number, and borrowing and repaying on a festival, one each. The flags mark an outsider and parties who are particular with one another. Household members are not particular, so only outsiders are excluded. -/
namespace Talmud.CastingLotsWithOutsiders
open Catalog

def words : List String := ["מפיס", "אדם", "עם", "בניו", "וכו':", "עם", "בניו", "ועם", "בני", "ביתו", "אין", "ועם", "אחר", "לא", "מאי", "טעמא", "כדרב", "יהודה", "אמר", "שמואל", "דאמר", "רב", "יהודה", "אמר", "שמואל", "בני", "חבורה", "המקפידין", "זה", "על", "זה", "עוברין", "משום", "מדה", "ומשום", "משקל", "ומשום", "מנין", "ומשום", "לווין", "ופורעין", "ביו\"ט"]

abbrev offenses (measure weight number loans : Nat) : Nat := measure + weight + number + loans
abbrev lotsForbidden (outsider particular : Bool) := outsider && particular

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 16).take 2 = ["כדרב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 3 = ["אמר", "שמואל", "דאמר"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 31).take 10 = ["עוברין", "משום", "מדה", "ומשום", "משקל", "ומשום", "מנין", "ומשום", "לווין", "ופורעין"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → offenses a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold offenses
  omega

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 9 = ["עם", "בניו", "ועם", "בני", "ביתו", "אין", "ועם", "אחר", "לא"]) ∧
    (lotsForbidden false p = false ∧ lotsForbidden true true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CastingLotsWithOutsiders
