import VerifiedTalmud.Catalog
/-! 43b:5. Count unblemished, blemished and unconsecrated animals once each. The objection needs a verse that speaks of eaters and still extends the things eaten. It is raised by Rav Natan, named here as the father of Rav Huna. The catalog has an entry for the son only. -/
namespace Talmud.FatOfThreeKinds
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "נתן", "אבוה", "דרב", "הונא", "(בריה", "דרב", "נתן)", "וכל", "היכא", "דקאי", "באוכלין", "לא", "מרבה", "נאכלין", "והא", "תניא", "(ויקרא", "ז,", "כה)", "כי", "כל", "אוכל", "חלב", "מן", "הבהמה", "אשר", "יקריב", "אין", "לי", "אלא", "חלב", "תמימין", "שראוי", "ליקרב", "חלב", "בעלי", "מומין", "מנין", "ת\"ל", "מן", "הבהמה", "חלב", "חולין", "מניין", "ת\"ל", "כי", "כל", "והא", "הכא", "דקאי", "באוכלין", "וקא", "מרבה", "נאכלין"]

abbrev counterexample (eatersContext extendsEaten : Bool) := eatersContext && extendsEaten

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 5).take 2 = ["דרב", "הונא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     (words.drop 30).take 11 = ["אין", "לי", "אלא", "חלב", "תמימין", "שראוי", "ליקרב", "חלב", "בעלי", "מומין", "מנין"] ∧
     (words.drop 44).take 3 = ["חלב", "חולין", "מניין"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     (words.drop 50).take 7 = ["והא", "הכא", "דקאי", "באוכלין", "וקא", "מרבה", "נאכלין"]) ∧
    (counterexample a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FatOfThreeKinds
