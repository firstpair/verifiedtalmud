import VerifiedTalmud.Catalog
/-! 9b:4. Assume removal takes the whole item away. The first formulation grants possible leftovers. Track presence at the original place only. The alternative formulation treats dragging away as certain. Test both possible values of consumption with no further source of removal. -/
namespace Talmud.RemovalWithoutCertainConsumption
open Catalog

def words : List String := ["ואיבעית", "אימא", "התם", "ודאי", "וודאי", "הוא", "כיון", "דחולדה", "וברדלס", "מצויין", "שם", "ודאי", "גררוהו", "בההיא", "שעתא", "נהי", "דשיורי", "משיירא", "מיגרר", "מיהת", "ודאי", "גררום", "בההיא", "שעתא", "(לישנא", "אחרינא", "נהי", "דודאי", "אכלום", "לא", "אמרינן", "ודאי", "גררוהו", "לחורייהו", "אמרינן)"]

abbrev remains1432 (dragged consumed : Bool) := !dragged && !consumed

theorem textualCase (c : Bool) :
    ((words.drop 11).take 4 = ["ודאי", "גררוהו", "בההיא", "שעתא"] ∧
     (words.drop 15).take 9 = ["נהי", "דשיורי", "משיירא", "מיגרר", "מיהת", "ודאי", "גררום", "בההיא", "שעתא"]) ∧
    (remains1432 true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    ((words.drop 26).take 9 = ["נהי", "דודאי", "אכלום", "לא", "אמרינן", "ודאי", "גררוהו", "לחורייהו", "אמרינן)"]) ∧
    ((remains1432 d false = false ∧ remains1432 d true = false) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RemovalWithoutCertainConsumption
