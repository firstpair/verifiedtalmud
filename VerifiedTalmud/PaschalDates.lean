import VerifiedTalmud.Catalog
/-! 7b:9–10. SCOPE Compare the peace offerings of the fourteenth and fifteenth as explained by Ashi. -/
namespace Talmud.PaschalDates
open Catalog

def witness : List String := ["מאי", "שנא", "חגיגת", "יום", "טוב", "הראשון", "של", "פסח", "אמר", "רב", "אשי", "הא", "קא", "משמע", "לן", "חגיגת", "חמשה", "עשר", "אין", "חגיגת", "ארבעה", "עשר", "לא"]

def restriction (p : Person) (d : Nat) := p = «rav-ashi» ∧ d = 15

theorem wording : restriction «rav-ashi» 15 ∧ witness[10]? = some "אשי" ∧ witness.drop 15 =
    ["חגיגת","חמשה","עשר","אין","חגיגת","ארבעה","עשר","לא"] := by unfold restriction; decide

theorem singleStep (d : Nat) (h : d = 14 ∨ d = 15) :
    ¬restriction «rav-ashi» d ↔ restriction «rav-ashi» (d+1) := by
  simp [restriction]; omega

theorem unique (a b : Nat) (x : a = 14 ∨ a = 15) (y : b = 14 ∨ b = 15) :
    (¬restriction «rav-ashi» a ∧ restriction «rav-ashi» b) ↔ a < b := by
  simp [restriction]; omega

end Talmud.PaschalDates
