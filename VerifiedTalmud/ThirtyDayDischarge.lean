import VerifiedTalmud.Catalog
/-! 20a:11. Count the days of the discharge period. Assume months of thirty days. The paragraph gives the months and Zeiri’s minimum but not this conversion. -/
namespace Talmud.ThirtyDayDischarge
open Catalog

def words : List String := ["שטינפה", "בסוף", "ששה", "ואיכא", "בינייהו", "דזעירי", "דאמר", "זעירי", "אין", "טינוף", "פחות", "משלשים", "יום"]

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 7).take 1 = ["זעירי"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «zeiri» = true ∧
     (words.drop 8).take 5 = ["אין", "טינוף", "פחות", "משלשים", "יום"]) ∧
    (d < 30 → ¬ 30 ≤ d) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Nat) :
    (inPassage «zeiri» = true ∧
     (words.drop 0).take 3 = ["שטינפה", "בסוף", "ששה"]) ∧
    (m = 6 → 30 * m = 180) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirtyDayDischarge
