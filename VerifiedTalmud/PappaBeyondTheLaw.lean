import VerifiedTalmud.Catalog
/-! 97a:11. The flags record a legal duty to return the land and a decision to go beyond the letter of the law. The reply places Rav Pappa’s case under the second. Only these two grounds for a return are considered. -/
namespace Talmud.PappaBeyondTheLaw
open Catalog

def words : List String := ["תא", "שמע", "דההוא", "גברא", "דזבין", "ארעא", "לרב", "פפא", "דאצטריכו", "ליה", "זוזי", "למיזבן", "תורי", "לסוף", "לא", "איצטריכו", "ליה", "ואהדריה", "ניהליה", "רב", "פפא", "לארעיה", "רב", "פפא", "לפנים", "משורת", "הדין", "הוא", "דעבד"]

abbrev returned (required generous : Bool) := required || generous

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 7).take 1 = ["פפא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 24).take 5 = ["לפנים", "משורת", "הדין", "הוא", "דעבד"]) ∧
    (returned false g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (r g : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 13).take 6 = ["לסוף", "לא", "איצטריכו", "ליה", "ואהדריה", "ניהליה"]) ∧
    (returned r g = false ↔ r = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

end Talmud.PappaBeyondTheLaw
