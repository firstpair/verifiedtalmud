import VerifiedTalmud.Catalog
/-! 20b:9–10. The flag says whether the owner loses by it. One benefits and the other loses nothing, so he is exempt. The house is pledged to the upper story, so the owner would lose nothing either way. -/
namespace Talmud.BuildingAndLivingBelow
open Catalog

def paragraph9 : List String := ["ת\"ש", "הבית", "והעלייה", "של", "שנים", "שנפלו", "אמר", "בעל", "העלייה", "לבעל", "הבית", "לבנות", "והוא", "אינו", "רוצה", "הרי", "בעל", "העלייה", "בונה", "בית", "ויושב", "בה", "עד", "שיתן", "לו", "יציאותיו"]
def paragraph10 : List String := ["יציאותיו", "הוא", "דמחייב", "ליה", "בעל", "הבית", "הא", "שכרו", "לא", "ש\"מ", "זה", "נהנה", "וזה", "לא", "חסר", "פטור", "שאני", "התם", "דביתא", "לעלייה", "משתעבד"]

def words : List String := paragraph9 ++ paragraph10
abbrev owesRent2265 (ownerLoses : Bool) := ownerLoses

theorem textualCase  :
    ((words.drop 26).take 9 = ["יציאותיו", "הוא", "דמחייב", "ליה", "בעל", "הבית", "הא", "שכרו", "לא"]) ∧
    (owesRent2265 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 5 = ["שאני", "התם", "דביתא", "לעלייה", "משתעבד"]) ∧
    (owesRent2265 false = false ∧ owesRent2265 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuildingAndLivingBelow
