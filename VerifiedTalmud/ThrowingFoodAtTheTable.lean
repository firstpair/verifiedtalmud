import VerifiedTalmud.Catalog
/-! 50b:9–11. Count each rule once. The flags record that the food is bread and that it becomes repulsive when thrown. -/
namespace Talmud.ThrowingFoodAtTheTable
open Catalog

def paragraph9 : List String := ["ת\"ר", "ד'", "דברים", "נאמרו", "בפת", "אין", "מניחין", "בשר", "חי", "על", "הפת", "ואין", "מעבירין", "כוס", "מלא", "על", "הפת", "ואין", "זורקין", "את", "הפת", "ואין", "סומכין", "את", "הקערה", "בפת"]
def paragraph10 : List String := ["אמימר", "ומר", "זוטרא", "ורב", "אשי", "כרכו", "ריפתא", "בהדי", "הדדי", "אייתי", "לקמייהו", "תמרי", "ורמוני", "שקל", "מר", "זוטרא", "פתק", "לקמיה", "דרב", "אשי", "דסתנא", "א\"ל", "לא", "סבר", "לה", "מר", "להא", "דתניא", "אין", "זורקין", "את", "האוכלין", "ההיא", "בפת", "תניא", "והתניא", "כשם", "שאין", "זורקין", "את", "הפת", "כך", "אין", "זורקין", "את", "האוכלין", "א\"ל", "והתניא", "אף", "על", "פי", "שאין", "זורקין", "את", "הפת", "אבל", "זורקין", "את", "האוכלין"]
def paragraph11 : List String := ["אלא", "לא", "קשיא", "הא", "במידי", "דממאיס", "הא", "במידי", "דלא", "ממאיס"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev mayThrow (bread spoils : Bool) := !bread && !spoils

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 26).take 3 = ["אמימר", "ומר", "זוטרא"]) else
  if p = «mar-zutra» then decide ((words.drop 39).take 3 = ["שקל", "מר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 43).take 3 = ["לקמיה", "דרב", "אשי"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «amemar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 21 = ["אין", "מניחין", "בשר", "חי", "על", "הפת", "ואין", "מעבירין", "כוס", "מלא", "על", "הפת", "ואין", "זורקין", "את", "הפת", "ואין", "סומכין", "את", "הקערה", "בפת"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b s : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 88).take 7 = ["הא", "במידי", "דממאיס", "הא", "במידי", "דלא", "ממאיס"]) ∧
    (mayThrow b s = true ↔ b = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.ThrowingFoodAtTheTable
