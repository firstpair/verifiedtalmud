import VerifiedTalmud.Catalog
/-! 15a:3–4. The number is the year of the Sabbatical cycle: the third going into the fourth. The flag marks a tree handled by everyone in the Sabbatical Year; the number is the three years the Gemara gives. -/
namespace Talmud.EtrogHandledInTheSabbaticalYear
open Catalog

def paragraph3 : List String := ["מאי", "שנא", "התם", "דקתני", "אם", "היתה", "שניה", "נכנסת", "לשלישית", "ומאי", "שנא", "הכא", "דקתני", "אם", "היתה", "שלישית", "נכנסת", "לרביעית"]
def paragraph4 : List String := ["מילתא", "אגב", "אורחיה", "קמ\"ל", "דאתרוג", "קשיא", "ליה", "ידא", "ואיידי", "דממשמשי", "ביה", "כולי", "עלמא", "בשביעית", "לא", "טעין", "פרי", "עד", "תלת", "שנין"]

def words : List String := paragraph3 ++ paragraph4
abbrev nextYear (yr : Nat) : Nat := yr + 1
abbrev fruitless (handledInSeventh : Bool) (years : Nat) : Nat := if handledInSeventh then years else 0

theorem textualCase (n : Nat) :
    ((words.drop 13).take 5 = ["אם", "היתה", "שלישית", "נכנסת", "לרביעית"]) ∧
    (nextYear 3 = 4 ∧ nextYear n = n + 1) := by
  refine ⟨by decide, ?_⟩
  unfold nextYear
  omega

theorem consequence  :
    ((words.drop 31).take 7 = ["בשביעית", "לא", "טעין", "פרי", "עד", "תלת", "שנין"]) ∧
    (fruitless true 3 = 3 ∧ fruitless false 3 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EtrogHandledInTheSabbaticalYear
