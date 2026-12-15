import VerifiedTalmud.Catalog
/-! 23b:15–16. 0 = it grazes with the herd, 1 = it is buried, 2 = its flesh goes to the place of burning. Before slaughter it grazes, after slaughter it is buried, after the blood is sprinkled the flesh is burned. The first flag marks that it was stoned, the second that it was released to graze. Before stoning it goes to graze with the herd; once stoned, benefit from it is permitted. -/
namespace Talmud.GuiltOfferingAndTheStonedOx
open Catalog

def paragraph15 : List String := ["אשם", "ודאי", "אינו", "כן", "עד", "שלא", "נשחט", "יצא", "וירעה", "בעדר", "משנשחט", "הרי", "זה", "יקבר", "נזרק", "הדם", "הבשר", "יצא", "לבית", "השריפה"]
def paragraph16 : List String := ["שור", "הנסקל", "אינו", "כן", "עד", "שלא", "נסקל", "יצא", "וירעה", "בעדר", "משנסקל", "מותר", "בהנאה"]

def words : List String := paragraph15 ++ paragraph16
abbrev disposal (slaughtered bloodSprinkled : Bool) : Nat := if bloodSprinkled then 2 else if slaughtered then 1 else 0
abbrev benefitAllowed (stoned grazesFree : Bool) : Bool := stoned || grazesFree

theorem textualCase  :
    ((words.drop 0).take 4 = ["אשם", "ודאי", "אינו", "כן"]) ∧
    (disposal false false = 0 ∧ disposal true false = 1 ∧ disposal true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 4 = ["שור", "הנסקל", "אינו", "כן"]) ∧
    (benefitAllowed true false = true ∧ benefitAllowed false true = true ∧ benefitAllowed false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuiltOfferingAndTheStonedOx
