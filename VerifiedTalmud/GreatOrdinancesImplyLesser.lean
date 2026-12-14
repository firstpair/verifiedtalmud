import VerifiedTalmud.Catalog
/-! 112b:2. A true flag marks the wording that calls the rules ordinances. Let g count great ordinances, k lesser ones and t all of them, each counted once. -/
namespace Talmud.GreatOrdinancesImplyLesser
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "הלכות", "גדולות", "שנו", "כאן", "הני", "הלכתא", "נינהו", "הני", "תקנות", "נינהו", "אלא", "אמר", "רב", "יהודה", "אמר", "שמואל", "תקנות", "גדולות", "שנו", "כאן", "גדולות", "מכלל", "דאיכא", "קטנות"]

abbrev kept (ordinance : Bool) := ordinance

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 6 = ["הני", "הלכתא", "נינהו", "הני", "תקנות", "נינהו"] ∧
     (words.drop 21).take 4 = ["תקנות", "גדולות", "שנו", "כאן"]) ∧
    (kept o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (g k t : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 25).take 4 = ["גדולות", "מכלל", "דאיכא", "קטנות"]) ∧
    (g + k = t → 0 < k → g < t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GreatOrdinancesImplyLesser
