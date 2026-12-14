import VerifiedTalmud.Catalog
/-! 17b:10–11. The numbers are degrees of impurity, the higher number the lighter. Food of first degree and food of second degree join to impart the lighter, the second. All foods join to make up an egg-bulk; the amounts add, and the measure is reached once their sum is at least an egg-bulk. -/
namespace Talmud.FoodsJoinForTheLighterImpurity
open Catalog

def paragraph10 : List String := ["מתני׳", "האוכל", "שנטמא", "באב", "הטומאה", "ושנטמא", "בולד", "הטומאה", "מצטרפין", "זה", "עם", "זה", "לטמא", "בקל", "שבשניהם", "כל", "האוכלים", "מצטרפין", "זה", "עם", "זה", "לפסול", "הגוייה", "כבחצי", "פרס", "כבמזון"]
def paragraph11 : List String := ["שתי", "סעודות", "לעירוב", "וכביצה", "לטמא", "טומאת", "אוכלין", "וכגרוגרת", "להוצאת", "שבת", "וככותבת", "ביום", "הכפורים", "כל", "המשקין", "מצטרפין", "זו", "עם", "זו", "לפסול", "את", "הגוייה", "ברביעית", "וכמלא", "לוגמא", "ביום", "הכפורים"]

def words : List String := paragraph10 ++ paragraph11
abbrev lighter (a b : Nat) : Nat := if a ≤ b then b else a
abbrev reaches (amount measure : Nat) : Bool := decide (measure ≤ amount)

theorem textualCase (a b : Nat) :
    ((words.drop 12).take 3 = ["לטמא", "בקל", "שבשניהם"]) ∧
    (lighter 1 2 = 2 ∧ a ≤ lighter a b ∧ b ≤ lighter a b) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_, ?_⟩ <;> unfold lighter <;> split <;> omega

theorem consequence (a b e : Nat) :
    ((words.drop 29).take 4 = ["וכביצה", "לטמא", "טומאת", "אוכלין"]) ∧
    (reaches (a + b) e = true ↔ e ≤ a + b) := by
  refine ⟨by decide, ?_⟩
  simp [reaches]

end Talmud.FoodsJoinForTheLighterImpurity
