import VerifiedTalmud.Catalog
/-! 22a:3. Rava was distressed because of Abaye, who received greater greetings from Heaven; the relation goes from Rava to Abaye and not back. They told him it should suffice him that he protects the whole city; the flag says the protection extends to the whole city. -/
namespace Talmud.RavaProtectsTheCity
open Catalog

def words : List String := ["הוה", "קא", "חלשא", "דעתיה", "דרבא", "משום", "דאביי", "אמרו", "ליה", "מסתייך", "דקא", "מגנית", "אכולה", "כרכא"]

abbrev comparedWith (p q : Person) : Bool := decide (p = «rava» ∧ q = «abaye»)
abbrev shields (p : Person) (wholeCity : Bool) : Bool := decide (p = «rava») && wholeCity

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["דרבא"]) else
  if p = «abaye» then decide ((words.drop 6).take 1 = ["דאביי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 7 = ["הוה", "קא", "חלשא", "דעתיה", "דרבא", "משום", "דאביי"]) ∧
    (comparedWith «rava» «abaye» = true ∧ comparedWith «abaye» «rava» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 5 = ["מסתייך", "דקא", "מגנית", "אכולה", "כרכא"]) ∧
    (shields «rava» true = true ∧ shields «abaye» true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaProtectsTheCity
