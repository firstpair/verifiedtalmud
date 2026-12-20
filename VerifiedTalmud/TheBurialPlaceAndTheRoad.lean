import VerifiedTalmud.Catalog
/-! 81b:16. Rav Beivai confines the displacement case to obstruction. Compare a move to a fallow field of rank zero with a plowed field of rank one as the alternative. For a move permitted on account of obstruction, rank fallow, plowed and sown from zero to two. The two stated preferences compose and equal ranks leave both options open. -/
namespace Talmud.TheBurialPlaceAndTheRoad
open Catalog

def words : List String := ["ומת", "מצוה", "קנה", "מקומו:", "ורמינהי", "המוצא", "מת", "מוטל", "באיסרטיא", "מפנהו", "לימין", "איסרטיא", "או", "לשמאל", "איסרטיא", "שדה", "בור", "ושדה", "ניר", "מפנהו", "לשדה", "בור"]
def context81bp18 : List String := ["אמר", "רב", "ביבי", "במוטל", "על", "המיצר", "מתוך", "שניתן", "לפנותו", "מפנהו", "לכל", "מקום", "שירצה"]
def context81bp17 : List String := ["שדה", "ניר", "ושדה", "זרע", "מפנהו", "לשדה", "ניר", "היו", "שתיהן", "בורות", "שתיהן", "נירות", "שתיהן", "זרועות", "מפנהו", "למקום", "שירצה"]


def permitted (obstructs : Bool) (chosen other : Nat) :=
  obstructs = true ∧ chosen ≤ other

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi» then decide ((context81bp18.drop 0).take 3 = ["אמר", "רב", "ביבי"]) else
  false

theorem exception (blocks : Bool) :
    (inPassage «rav-bivi» = true ∧
     (words.drop 0).take 4 = ["ומת", "מצוה", "קנה", "מקומו:"] ∧
     (words.drop 5).take 5 = ["המוצא", "מת", "מוטל", "באיסרטיא", "מפנהו"]) ∧
    (permitted blocks 0 1 ↔ blocks = true) := by
  refine ⟨by decide, ?_⟩
  simp [permitted]

theorem priority (x y : Nat) :
    (inPassage «rav-bivi» = true ∧
     (context81bp17.drop 0).take 7 = ["שדה", "ניר", "ושדה", "זרע", "מפנהו", "לשדה", "ניר"] ∧
     (context81bp17.drop 14).take 3 = ["מפנהו", "למקום", "שירצה"] ∧
     (words.drop 15).take 7 = ["שדה", "בור", "ושדה", "ניר", "מפנהו", "לשדה", "בור"]) ∧
    (permitted true 0 1 ∧ permitted true 1 2 ∧ permitted true 0 2 ∧ ((permitted true x y ∧ permitted true y x) ↔ x = y)) := by
  refine ⟨by decide, ?_⟩
  simp [permitted] <;> omega

end Talmud.TheBurialPlaceAndTheRoad
