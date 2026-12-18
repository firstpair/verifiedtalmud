import VerifiedTalmud.Catalog
/-! 20b:10. The flag says whether it was demolished. He must provide a house. -/
namespace Talmud.LeprousRentedHouse
open Catalog

def words : List String := ["ואיכא", "דמתני", "לה", "אהא", "המשכיר", "בית", "לחברו", "ונתנגע", "אף", "על", "פי", "שחלטו", "כהן", "אומר", "לו", "הרי", "שלך", "לפניך", "נתצו", "חייב", "להעמיד", "לו", "בית"]

abbrev mustProvide2942 (demolished : Bool) : Bool := demolished

theorem textualCase  :
    ((words.drop 4).take 4 = ["המשכיר", "בית", "לחברו", "ונתנגע"]) ∧
    (mustProvide2942 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 5 = ["נתצו", "חייב", "להעמיד", "לו", "בית"]) ∧
    (mustProvide2942 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeprousRentedHouse
