import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 51a:14. The flags mark the Rabbis’ reading of “this” and that the corners are included. The Shabbat limit is measured as a square, corners included. Rav Ḥananya (רב חנניה) is taken as the catalog’s Rav Ḥananya (רב חנניא). Each side is two thousand cubits (51a:7), and a square has four sides. -/
namespace Talmud.LikeThisAllWhoRestOnShabbat
open Catalog

def words : List String := ["ורבנן", "תני", "רב", "חנניה", "אומר", "כזה", "יהו", "כל", "שובתי", "שבת"]

abbrev squared (rabbisReading cornersIncluded : Bool) : Bool := rabbisReading && cornersIncluded
abbrev perimeter (side : Nat) : Nat := 4 * side

def inPassage (p : Person) : Bool :=
  if p = «rav-hananya» then decide ((words.drop 1).take 3 = ["תני", "רב", "חנניה"]) else
  false

theorem textualCase (r c : Bool) :
    (inPassage «rav-hananya» = true ∧
     (words.drop 5).take 5 = ["כזה", "יהו", "כל", "שובתי", "שבת"]) ∧
    (squared r c = true ↔ r = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence (s : Nat) :
    (inPassage «rav-hananya» = true ∧
     (words.drop 0).take 5 = ["ורבנן", "תני", "רב", "חנניה", "אומר"]) ∧
    (s = 2000 → perimeter s = 8000) := by
  refine ⟨by decide, ?_⟩
  unfold perimeter
  omega

end Talmud.LikeThisAllWhoRestOnShabbat
