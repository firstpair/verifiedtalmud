import VerifiedTalmud.Catalog
/-! 8a:2–3. The square exceeds the circle by a quarter of the square, so three quarters of the square’s perimeter equal the circle’s. The corners of the inscribed square project, so the surrounding circle exceeds the square’s sixteen. -/
namespace Talmud.SquareAroundCircle
open Catalog

def paragraph2 : List String := ["מכדי", "כמה", "מרובע", "יותר", "על", "העיגול", "רביע", "בשיתסר", "סגי"]
def paragraph3 : List String := ["ה\"מ", "בעיגול", "דנפיק", "מגו", "ריבועא", "אבל", "ריבועא", "דנפיק", "מגו", "עגולא", "בעיא", "טפי", "משום", "מורשא", "דקרנתא"]

def words : List String := paragraph2 ++ paragraph3


theorem textualCase (c sq : Nat) :
    ((words.drop 1).take 7 = ["כמה", "מרובע", "יותר", "על", "העיגול", "רביע", "בשיתסר"]) ∧
    (c = 12 → 4*c = 3*sq → sq = 16) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (sq need : Nat) :
    ((words.drop 15).take 6 = ["ריבועא", "דנפיק", "מגו", "עגולא", "בעיא", "טפי"]) ∧
    (sq = 16 → need > sq → need > 16) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SquareAroundCircle
