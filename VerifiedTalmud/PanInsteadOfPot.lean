import VerifiedTalmud.Catalog
/-! 102b:10–11. The flag says whether as vowed. Invalid. -/
namespace Talmud.PanInsteadOfPot
open Catalog

def paragraph10 : List String := ["מתני׳", "האומר", "הרי", "עלי", "במחבת", "והביא", "במרחשת", "במרחשת", "והביא", "במחבת", "מה", "שהביא", "הביא", "וידי", "חובתו", "לא", "יצא"]
def paragraph11 : List String := ["זו", "להביא", "במחבת", "והביא", "במרחשת", "במרחשת", "והביא", "במחבת", "הרי", "זו", "פסולה"]

def words : List String := paragraph10 ++ paragraph11
abbrev fulfilled4305 (asVowed : Bool) : Bool := asVowed

theorem textualCase  :
    ((words.drop 10).take 7 = ["מה", "שהביא", "הביא", "וידי", "חובתו", "לא", "יצא"]) ∧
    (fulfilled4305 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["זו", "להביא", "במחבת", "והביא", "במרחשת"]) ∧
    (fulfilled4305 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PanInsteadOfPot
