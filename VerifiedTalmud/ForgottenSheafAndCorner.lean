import VerifiedTalmud.Catalog
/-! 131b:1. Forgotten sheaf and corner. A forgotten sheaf. -/
namespace Talmud.ForgottenSheafAndCorner
open Catalog

def words : List String := ["השכחה", "והפאה", "דכתיב", "(ויקרא", "כג,", "כב)", "ובקוצרכם", "את", "קציר", "ארצכם", "לא", "תכלה", "פאת", "שדך", "בקוצרך", "ולקט", "קצירך", "וגו'", "(דברים", "כד,", "יט)", "כי", "תקצור", "קצירך", "בשדך", "ושכחת", "עומר", "בשדה"]

abbrev gifts3759 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 2 = ["השכחה", "והפאה"]) ∧
    (gifts3759 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 3 = ["ושכחת", "עומר", "בשדה"]) ∧
    (gifts3759 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForgottenSheafAndCorner
