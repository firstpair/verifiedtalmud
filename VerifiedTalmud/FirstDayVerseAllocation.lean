import VerifiedTalmud.Catalog

namespace Talmud.FirstDayVerseAllocation
open Catalog

/- SOURCE: Chagigah 12a:5–6.
MODELING: Count Rav's ten distinct items once by the proof verses supplied. Verse two includes darkness, the two unformed terms, wind and water. Light belongs to verse three. -/

def distribution (p : Person) (firstVerse : Nat) (secondVerse : Nat) (thirdVerse : Nat) (fifthVerse : Nat) (total : Nat) := p=rav ∧ firstVerse=2 ∧ secondVerse=5 ∧ thirdVerse=1 ∧ fifthVerse=2 ∧ total=firstVerse+secondVerse+thirdVerse+fifthVerse

theorem halfFromOneVerse (firstVerse : Nat) (secondVerse : Nat) (thirdVerse : Nat) (fifthVerse : Nat) (total : Nat) : distribution rav firstVerse secondVerse thirdVerse fifthVerse total → total=10 ∧ secondVerse=firstVerse+thirdVerse+fifthVerse := by
  unfold distribution at *
  grind

theorem splitPair (firstVerse : Nat) (secondVerse : Nat) (thirdVerse : Nat) (fifthVerse : Nat) (total : Nat) : distribution rav firstVerse secondVerse thirdVerse fifthVerse total → ∀ n, n+1=secondVerse+thirdVerse → firstVerse+n+fifthVerse=9 := by
  unfold distribution at *
  grind

end Talmud.FirstDayVerseAllocation
