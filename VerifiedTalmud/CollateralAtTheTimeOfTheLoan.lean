import VerifiedTalmud.Catalog
/-! 114b:7. He must return it. The first flag is taking a pledge; the second that it was taken at the time of the loan. Rava explains that then he need not return it; the prohibitions apply to the first clause. -/
namespace Talmud.CollateralAtTheTimeOfTheLoan
open Catalog

def words : List String := ["רבא", "אמר", "הכי", "קאמר", "המלוה", "את", "חבירו", "אינו", "רשאי", "למשכנו", "ואם", "משכנו", "חייב", "להחזיר", "לו", "במה", "דברים", "אמורים", "שמשכנו", "שלא", "בשעת", "הלואתו", "אבל", "משכנו", "בשעת", "הלואתו", "אינו", "חייב", "להחזיר", "לו", "ועובר", "בכל", "השמות", "הללו", "ארישא"]

abbrev mustReturn (tookPledge atLoanTime : Bool) := tookPledge && !atLoanTime

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 5 = ["ואם", "משכנו", "חייב", "להחזיר", "לו"]) ∧
    (mustReturn true false = true ∧ mustReturn false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 8 = ["אבל", "משכנו", "בשעת", "הלואתו", "אינו", "חייב", "להחזיר", "לו"]) ∧
    (mustReturn t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CollateralAtTheTimeOfTheLoan
