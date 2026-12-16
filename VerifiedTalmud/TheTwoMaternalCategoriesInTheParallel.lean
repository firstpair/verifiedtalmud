import VerifiedTalmud.Catalog
/-! 3:12:11. Compare only membership in the two lists, without equating their legal consequences. Follow the aligned disjunctive reading of the Hebrew conjunction. A child in the second category alone tests the effect of omitting that category. The flags track descriptions in the quotation. -/
namespace Talmud.TheTwoMaternalCategoriesInTheParallel
open Catalog

def words : List String := ["וְאֵי", "זֶה", "זֶה.", "זֶה", "וְולַד", "שִׁפְחָה", "וְנָכְרִית.", "תַּמָּן", "תַּנִּינָן.", "חוּץ", "מִמַּה", "שֶׁיֵּשׁ", "לוֹ", "מִן", "הַשִּׁפְחָה", "וּמִן", "הַנָּכְרִית."]

abbrev local1088 (servant gentile : Bool) := servant || gentile
abbrev excepted1088 (servant gentile : Bool) := !( !servant && !gentile )

theorem textualCase (s g : Bool) :
    ((words.drop 3).take 4 = ["זֶה", "וְולַד", "שִׁפְחָה", "וְנָכְרִית."] ∧
     (words.drop 9).take 8 = ["חוּץ", "מִמַּה", "שֶׁיֵּשׁ", "לוֹ", "מִן", "הַשִּׁפְחָה", "וּמִן", "הַנָּכְרִית."]) ∧
    (local1088 s g = excepted1088 s g) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

theorem consequence (s g : Bool) :
    ((words.drop 9).take 8 = ["חוּץ", "מִמַּה", "שֶׁיֵּשׁ", "לוֹ", "מִן", "הַשִּׁפְחָה", "וּמִן", "הַנָּכְרִית."]) ∧
    (excepted1088 s g ≠ s ↔ s = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

end Talmud.TheTwoMaternalCategoriesInTheParallel
