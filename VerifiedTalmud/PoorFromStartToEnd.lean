import VerifiedTalmud.Catalog
/-! 17b:10. Poor. Throughout. -/
namespace Talmud.PoorFromStartToEnd
open Catalog

def words : List String := ["אלא", "מעתה", "(ויקרא", "יד,", "כא)", "ואם", "דל", "הוא", "הכי", "נמי", "עד", "שיהא", "בדלותו", "מתחלתו", "ועד", "סופו"]

abbrev required5572 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 3 = ["ואם", "דל", "הוא"]) ∧
    (required5572 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["עד", "שיהא", "בדלותו", "מתחלתו", "ועד", "סופו"]) ∧
    (required5572 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PoorFromStartToEnd
