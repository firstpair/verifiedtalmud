import VerifiedTalmud.Catalog
/-! 114b:5–6. A true flag marks a poor borrower. He attaches them to the last clause: the lender who took a pledge and did not return it. -/
namespace Talmud.SleepingWithThePledge
open Catalog

def paragraph5 : List String := ["ת\"ר", "(דברים", "כד,", "יב)", "ואם", "איש", "עני", "הוא", "לא", "תשכב", "בעבוטו", "הא", "עשיר", "שכיב", "מאי", "קאמר", "אמר", "רב", "ששת", "הכי", "קאמר", "ואם", "איש", "עני", "הוא", "לא", "תשכב", "ועבוטו", "אצלך", "הא", "עשיר", "שכיב", "ועבוטו", "אצלך"]
def paragraph6 : List String := ["ת\"ר", "המלוה", "את", "חבירו", "אינו", "רשאי", "למשכנו", "ואינו", "חייב", "להחזיר", "לו", "ועובר", "בכל", "השמות", "הללו", "מאי", "קאמר", "אמר", "רב", "ששת", "הכי", "קאמר", "המלוה", "את", "חבירו", "אינו", "רשאי", "למשכנו", "ואם", "משכנו", "חייב", "להחזיר", "לו", "ועובר", "בכל", "השמות", "הללו", "אסיפא"]

def words : List String := paragraph5 ++ paragraph6
abbrev maySleepWithPledge (poor : Bool) := !poor
abbrev transgresses (tookPledge returned : Bool) := tookPledge && !returned

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 16).take 6 = ["אמר", "רב", "ששת", "הכי", "קאמר", "ואם"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 29).take 5 = ["הא", "עשיר", "שכיב", "ועבוטו", "אצלך"]) ∧
    (maySleepWithPledge p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 62).take 10 = ["ואם", "משכנו", "חייב", "להחזיר", "לו", "ועובר", "בכל", "השמות", "הללו", "אסיפא"]) ∧
    (transgresses true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SleepingWithThePledge
