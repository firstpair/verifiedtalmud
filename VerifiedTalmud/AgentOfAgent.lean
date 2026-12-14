import VerifiedTalmud.Catalog
/-! 29b:3. Number the first agent, his appointee and a further appointee in order of appointment. A last agent distinct from the first requires at least two. -/
namespace Talmud.AgentOfAgent
open Catalog

def words : List String := ["גמ׳", "אמרו", "ליה", "רבנן", "לאבימי", "בריה", "דר'", "אבהו", "בעי", "מיניה", "מרבי", "אבהו", "שליח", "דשליח", "משוי", "שליח", "או", "לא", "אמר", "להו", "הא", "לא", "תיבעי", "לכו", "מדקתני", "אין", "השליח", "האחרון", "מכלל", "דמשוי", "שליח"]

def inPassage (p : Person) : Bool :=
  if p = «avimi-b-abbahu» then decide ((words.drop 4).take 4 = ["לאבימי", "בריה", "דר'", "אבהו"]) else
  if p = «rabbi-abahu» then decide ((words.drop 10).take 2 = ["מרבי", "אבהו"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «avimi-b-abbahu» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 12).take 6 = ["שליח", "דשליח", "משוי", "שליח", "או", "לא"]) ∧
    (a < b → b < c → a < c ∧ c ≠ a) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «avimi-b-abbahu» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 24).take 7 = ["מדקתני", "אין", "השליח", "האחרון", "מכלל", "דמשוי", "שליח"]) ∧
    (1 < n → 1 ≤ n - 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AgentOfAgent
