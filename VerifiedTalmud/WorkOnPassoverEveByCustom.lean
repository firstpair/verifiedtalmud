import VerifiedTalmud.Catalog
/-! 50a:23. The first flag marks a place whose custom is to work, the second the hours before midday. Work is allowed only where that is the custom, and only until midday. The flags mark whether the place he left and the place he reached permit work. He bears the stringencies of both, so he may work only where both permit it. -/
namespace Talmud.WorkOnPassoverEveByCustom
open Catalog

def words : List String := ["מתני׳", "מקום", "שנהגו", "לעשות", "מלאכה", "בערבי", "פסחים", "עד", "חצות", "עושין", "מקום", "שנהגו", "שלא", "לעשות", "אין", "עושין", "ההולך", "ממקום", "שעושין", "למקום", "שאין", "עושין", "או", "ממקום", "שאין", "עושין", "למקום", "שעושין", "נותנין", "עליו", "חומרי", "מקום", "שיצא", "משם", "וחומרי", "מקום", "שהלך", "לשם"]

abbrev mayWork (customWorks beforeNoon : Bool) : Bool := customWorks && beforeNoon
abbrev travellerMayWork (originWorks destinationWorks : Bool) : Bool := originWorks && destinationWorks

theorem textualCase (n : Bool) :
    ((words.drop 1).take 9 = ["מקום", "שנהגו", "לעשות", "מלאכה", "בערבי", "פסחים", "עד", "חצות", "עושין"]) ∧
    (mayWork true true = true ∧ mayWork false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (o d : Bool) :
    ((words.drop 28).take 10 = ["נותנין", "עליו", "חומרי", "מקום", "שיצא", "משם", "וחומרי", "מקום", "שהלך", "לשם"]) ∧
    (travellerMayWork o false = false ∧ travellerMayWork false d = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

end Talmud.WorkOnPassoverEveByCustom
