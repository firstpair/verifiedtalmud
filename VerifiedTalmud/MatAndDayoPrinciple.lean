import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25b:3–4. Small jugs are pure with a zav yet impure by a corpse. A mat is stricter with a zav, so it is inferred to be impure by a corpse. Ravina, whom Rav Aḥa of Difti addresses, is not linked. Count impurity until evening as one day and corpse impurity as seven. Sufficiency would keep the shorter term taken from the source. -/
namespace Talmud.MatAndDayoPrinciple
open Catalog

def paragraph3 : List String := ["א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "והא", "האי", "תנא", "לא", "דריש", "דיו", "ואע\"ג", "דלא", "מפריך", "ק\"ו", "דתניא", "מפץ", "במת", "מניין", "ודין", "הוא", "ומה", "פכין", "קטנים", "שטהורים", "בזב", "מטמא", "במת", "מפץ", "שמטמא", "בזב", "אינו", "דין", "שיטמא", "במת"]
def paragraph4 : List String := ["וקמייתי", "לה", "בין", "לטומאת", "ערב", "בין", "לטומאת", "שבעה", "ואמאי", "אימא", "אהני", "ק\"ו", "לטומאת", "ערב", "ואהני", "דיו", "לאפוקי", "טומאת", "שבעה"]

def words : List String := paragraph3 ++ paragraph4
abbrev matImpureByCorpse (jugsImpureByCorpse matStricter : Bool) := jugsImpureByCorpse && matStricter

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 2).take 2 = ["אחא", "מדפתי"]) else
  false

theorem textualCase (j m : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     (words.drop 28).take 7 = ["מפץ", "שמטמא", "בזב", "אינו", "דין", "שיטמא", "במת"]) ∧
    (matImpureByCorpse true true = true ∧ (matImpureByCorpse j m = true → j = true)) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases m <;> decide

theorem consequence (evening week : Nat) :
    (inPassage «rav-aha-of-difti» = true ∧
     (words.drop 49).take 5 = ["ואהני", "דיו", "לאפוקי", "טומאת", "שבעה"]) ∧
    (evening = 1 → week = 7 → min evening week = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MatAndDayoPrinciple
