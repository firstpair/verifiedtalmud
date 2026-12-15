import VerifiedTalmud.Catalog
/-! 105b:8. Use early for the first three hours and track the presence of red streaks in the narrative. Compare the two appearances while holding hour and base color fixed. -/
namespace Talmud.TheContrastInTheRoostersCrest
open Catalog

def words : List String := ["איבעית", "אימא", "(ישעיהו", "כו,", "כ)", "לך", "עמי", "בא", "בחדריך", "וסגור", "דלתיך", "בעדך", "חבי", "כמעט", "רגע", "עד", "יעבור", "זעם", "אימת", "רתח", "בתלת", "שעי", "קמייתא", "כי", "חוורא", "כרבלתא", "דתרנגולא", "כל", "שעתא", "ושעתא", "נמי", "חוורא", "כל", "שעתא", "ושעתא", "אית", "ביה", "סוריקי", "סומקי", "ההיא", "שעתא", "לית", "ביה", "סוריקי", "סומקי"]

abbrev initialSign (early white : Bool) := early && white
abbrev refinedSign (early white streaks : Bool) := initialSign early white && !streaks

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 2).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (e w r : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 18).take 9 = ["אימת", "רתח", "בתלת", "שעי", "קמייתא", "כי", "חוורא", "כרבלתא", "דתרנגולא"] ∧
     (words.drop 32).take 7 = ["כל", "שעתא", "ושעתא", "אית", "ביה", "סוריקי", "סומקי"]) ∧
    (initialSign e w ≠ refinedSign e w r ↔ e = true ∧ w = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> cases r <;> decide

theorem consequence (e w : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 39).take 6 = ["ההיא", "שעתא", "לית", "ביה", "סוריקי", "סומקי"]) ∧
    (refinedSign e w false ≠ refinedSign e w true ↔ e = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

end Talmud.TheContrastInTheRoostersCrest
