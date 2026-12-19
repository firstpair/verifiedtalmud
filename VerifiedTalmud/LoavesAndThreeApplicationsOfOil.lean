import VerifiedTalmud.Catalog
/-! 74b:7–10. Each proposed addition has another ritual allocation, the bird’s blood or the prescribed applications of oil. The mishna’s reading includes the two loaves even when brought on their own, against the proposal to burn them. For the stated class of meal offerings count the initial oil in the utensil, mixing and pouring as distinct actions, each counted once. -/
namespace Talmud.LoavesAndThreeApplicationsOfOil
open Catalog

def paragraph7 : List String := ["שתי", "הלחם", "ולחם", "הפנים:", "ותו", "ליכא", "והא", "איכא", "חטאת", "העוף", "איכא", "דמה"]
def paragraph8 : List String := ["והאיכא", "לוג", "שמן", "של", "מצורע", "איכא", "מתנותיו"]
def paragraph9 : List String := ["ומאי", "בזו", "לאפוקי", "ממאן", "דאמר", "שתי", "הלחם", "הבאות", "בפני", "עצמן", "לשריפה", "אתיין", "קמשמע", "לן", "דבזו", "יפה", "כח", "כהנים", "לעולם:"]
def paragraph10 : List String := ["מתני׳", "כל", "המנחות", "הנעשות", "בכלי", "טעונות", "שלשה", "מתנות", "שמן", "יציקה", "ובלילה", "ומתן", "שמן", "בכלי", "קודם", "לעשייתן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
inductive Gift where
  | loaves | bread | bird | oil
  deriving DecidableEq
def otherPortion : Gift → Bool
  | .loaves | .bread => false
  | .bird | .oil => true
def applications (pour mix prepare : Bool) :=
  pour.toNat + mix.toNat + prepare.toNat

theorem textualCase (g : Gift) :
    ((words.drop 0).take 4 = ["שתי", "הלחם", "ולחם", "הפנים:"] ∧
     (words.drop 10).take 2 = ["איכא", "דמה"] ∧
     (words.drop 17).take 2 = ["איכא", "מתנותיו"] ∧
     (words.drop 33).take 5 = ["דבזו", "יפה", "כח", "כהנים", "לעולם:"]) ∧
    (otherPortion g = false ↔ g = .loaves ∨ g = .bread) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (p m v : Bool) :
    ((words.drop 39).take 4 = ["כל", "המנחות", "הנעשות", "בכלי"] ∧
     (words.drop 47).take 7 = ["יציקה", "ובלילה", "ומתן", "שמן", "בכלי", "קודם", "לעשייתן"]) ∧
    (applications p m v = 3 ↔ p = true ∧ m = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> cases v <;> decide

end Talmud.LoavesAndThreeApplicationsOfOil
