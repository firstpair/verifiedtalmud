import VerifiedTalmud.Catalog
/-! 3:7:3. The gloss raises the possibility that a living borrower has become wealthy. Consider only the poor share used for repayment. Loss of that status removes the basis for this separation. -/
namespace Talmud.LossOfEligibilityForThePoorShare
open Catalog

def words : List String := ["לֵית", "כָּאן", "אֵינוֹ", "חוֹשֵׁשׁ.", "אֲבָל", "חוֹשֵׁשׁ", "הוּא", "שֶׁלֹּא", "יַעֲשִׁיר", "הֶעָנִי.", "וְתַנֵּי", "כֵן.", "הַמַּלְוֶה", "מָעוֹת", "אֶת", "הֶעָנִי", "וְאֶת", "הֶעָשִׁיר", "אֵין", "מַפְרִישִׁין", "עֲלֵיהֶן.", "שֶׁאֵין", "מַפְרִישִׁין", "עַל", "הָאָבוּד."]

abbrev separate376 (alive poor : Bool) := alive && poor

theorem textualCase  :
    ((words.drop 4).take 6 = ["אֲבָל", "חוֹשֵׁשׁ", "הוּא", "שֶׁלֹּא", "יַעֲשִׁיר", "הֶעָנִי."]) ∧
    (separate376 true true ≠ separate376 true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 21).take 4 = ["שֶׁאֵין", "מַפְרִישִׁין", "עַל", "הָאָבוּד."]) ∧
    (separate376 a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LossOfEligibilityForThePoorShare
