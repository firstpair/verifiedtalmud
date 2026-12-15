import VerifiedTalmud.Catalog
/-! 24a:4–5. Two plow handles against three stands; three against five is void, though each may join other testimony. The numbers are the two estimates. No: a reflection in water, a lantern’s glass or the clouds is no sighting. The first flag marks the moon in the sky, the second a reflection. -/
namespace Talmud.PlowHandlesOfTheNewMoon
open Catalog

def paragraph4 : List String := ["ת\"ר", "אחד", "אומר", "גבוה", "ב'", "מרדעות", "ואחד", "אומר", "ג'", "עדותן", "קיימת", "אחד", "אומר", "ג'", "ואחד", "אומר", "ה'", "עדותן", "בטילה", "אבל", "מצטרפין", "לעדות", "אחרת"]
def paragraph5 : List String := ["ת\"ר", "ראינוהו", "במים", "ראינוהו", "בעששית", "ראינוהו", "בעבים", "אין", "מעידין", "עליו", "חציו", "במים", "חציו", "בעבים", "חציו", "בעששית", "אין", "מעידין", "עליו"]

def words : List String := paragraph4 ++ paragraph5
abbrev valid (a b : Nat) : Bool := decide (b ≤ a + 1)
abbrev testify (inSky reflected : Bool) : Bool := inSky && !reflected

theorem textualCase  :
    ((words.drop 1).take 10 = ["אחד", "אומר", "גבוה", "ב'", "מרדעות", "ואחד", "אומר", "ג'", "עדותן", "קיימת"]) ∧
    (valid 2 3 = true ∧ valid 3 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 24).take 9 = ["ראינוהו", "במים", "ראינוהו", "בעששית", "ראינוהו", "בעבים", "אין", "מעידין", "עליו"]) ∧
    (testify s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PlowHandlesOfTheNewMoon
