import VerifiedTalmud.Catalog
/-! 101b:2. The first flag marks that the boats are tied, the second that a small boat lies between them. Tied boats count as one domain. The flags are as before. Carrying directly between tied boats is obvious; the mishna’s new point is carrying by way of a small boat between them. -/
namespace Talmud.SmallBoatBetweenTiedShips
open Catalog

def words : List String := ["ספינות", "קשורות", "כו':", "פשיטא", "אמר", "רבא", "לא", "נצרכה", "אלא", "להתיר", "ביצית", "שביניהן"]

abbrev mayCarryVia (tied : Bool) : Bool := tied
abbrev newPoint (tied viaSmallBoat : Bool) : Bool := tied && viaSmallBoat

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["ספינות", "קשורות"]) ∧
    (mayCarryVia true = true ∧ mayCarryVia false = false ∧ newPoint s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["לא", "נצרכה", "אלא", "להתיר", "ביצית", "שביניהן"]) ∧
    (newPoint true b = b ∧ newPoint false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SmallBoatBetweenTiedShips
