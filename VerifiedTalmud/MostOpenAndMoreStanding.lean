import VerifiedTalmud.Catalog
import VerifiedTalmud.EqualWallSegments
/-! 16b:4. Read the initial wording literally. Treat openings and standing material as a disjoint partition in common units. Under the correction at 16b:5 many openings need not occupy a majority. For a fixed total breach width in integral units, one more unit is necessary and sufficient. -/
namespace Talmud.MostOpenAndMoreStanding
open Catalog

def words : List String := ["תא", "שמע", "דפנות", "הללו", "שרובן", "פתחים", "וחלונות", "מותר", "ובלבד", "שיהא", "עומד", "מרובה", "על", "הפרוץ"]

abbrev strict1643 := Talmud.EqualWallSegments.strictRule

theorem textualCase (s g : Nat) :
    ((words.drop 4).take 3 = ["שרובן", "פתחים", "וחלונות"] ∧
     (words.drop 8).take 6 = ["ובלבד", "שיהא", "עומד", "מרובה", "על", "הפרוץ"]) ∧
    (s + g < 2*g → ¬strict1643 s g) := by
  refine ⟨by decide, ?_⟩
  unfold strict1643 Talmud.EqualWallSegments.strictRule
  omega

theorem consequence (s g : Nat) :
    ((words.drop 7).take 7 = ["מותר", "ובלבד", "שיהא", "עומד", "מרובה", "על", "הפרוץ"]) ∧
    (strict1643 s g ↔ g+1 ≤ s) := by
  refine ⟨by decide, ?_⟩
  unfold strict1643 Talmud.EqualWallSegments.strictRule
  omega

end Talmud.MostOpenAndMoreStanding
