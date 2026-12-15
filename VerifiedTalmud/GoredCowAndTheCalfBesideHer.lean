import VerifiedTalmud.Catalog
/-! 46a:7–8. Half the damage for the cow and a quarter for the calf, since it is uncertain whether she gave birth before the goring. In quarters of full damage, the first flag marks the cow, the second the calf. Half the damage is collected from the cow and a quarter from the calf; for damage 4k that is 3k. -/
namespace Talmud.GoredCowAndTheCalfBesideHer
open Catalog

def paragraph7 : List String := ["מתני׳", "שור", "שנגח", "את", "הפרה", "ונמצא", "עוברה", "בצדה", "ואין", "ידוע", "אם", "עד", "שלא", "נגחה", "ילדה", "אם", "משנגחה", "ילדה", "משלם", "חצי", "נזק", "לפרה", "ורביע", "נזק", "לולד"]
def paragraph8 : List String := ["וכן", "פרה", "שנגחה", "את", "השור", "ונמצא", "ולדה", "בצדה", "ואין", "ידוע", "אם", "עד", "שלא", "נגחה", "ילדה", "אם", "משנגחה", "ילדה", "משתלם", "חצי", "נזק", "מן", "הפרה", "ורביע", "נזק", "מן", "הולד:"]

def words : List String := paragraph7 ++ paragraph8
abbrev quarters (cow calf : Bool) : Nat := (if cow then 2 else 0) + (if calf then 1 else 0)
abbrev collect (damage : Nat) : Nat := damage / 2 + damage / 4

theorem textualCase (c : Bool) :
    ((words.drop 18).take 7 = ["משלם", "חצי", "נזק", "לפרה", "ורביע", "נזק", "לולד"]) ∧
    (quarters true c = (if c then 3 else 2)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (k : Nat) :
    ((words.drop 43).take 9 = ["משתלם", "חצי", "נזק", "מן", "הפרה", "ורביע", "נזק", "מן", "הולד:"]) ∧
    (collect (4 * k) = 3 * k) := by
  refine ⟨by decide, ?_⟩
  unfold collect
  omega

end Talmud.GoredCowAndTheCalfBesideHer
