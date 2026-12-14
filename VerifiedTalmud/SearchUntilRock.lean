import VerifiedTalmud.Catalog
/-! 10a:9. The flags record reaching rock and reaching virgin soil. Only the two stopping points in this clause are modeled. -/
namespace Talmud.SearchUntilRock
open Catalog

def words : List String := ["וחכמים", "אומרים", "בודק", "עד", "שמגיע", "לסלע", "או", "לקרקע", "בתולה"]

abbrev stop (rock virgin : Bool) := rock || virgin

theorem textualCase (r v : Bool) :
    ((words.drop 2).take 7 = ["בודק", "עד", "שמגיע", "לסלע", "או", "לקרקע", "בתולה"]) ∧
    (stop r v = true ↔ r = true ∨ v = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases v <;> decide

theorem consequence (r v : Bool) :
    ((words.drop 0).take 2 = ["וחכמים", "אומרים"]) ∧
    (stop r v = false ↔ r = false ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases v <;> decide

end Talmud.SearchUntilRock
