import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 76b:17. Rav Pappa combines two measurements reported for the covering of a fracture. Strict majorities only. -/
namespace Talmud.FractureMajorities
open Catalog

def satisfies (p : Person) (coveredWidth width coveredAround around : Nat) :=
  p = «rav-pappa» ∧ width < 2 * coveredWidth ∧ around < 2 * coveredAround

def attribution17 : List String := ["ת\"ר", "נשבר", "העצם", "ויצא", "לחוץ", "אם", "עור", "ובשר", "חופין", "את", "רובו", "מותר", "אם", "לאו", "אסור", "וכמה", "רובו", "כי", "אתא", "רב", "דימי", "אמר", "ר'", "יוחנן", "רוב", "עוביו", "ואמרי", "לה", "רוב", "הקיפו", "אמר", "רב", "פפא", "הלכך", "בעינן", "רוב", "עוביו", "ובעינן", "רוב", "הקיפו"]

def participant (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((attribution17.drop 19).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution17.drop 22).take 2 = ["ר'", "יוחנן"]) else
  false

theorem monotone (x y w a u v : Nat) (h : satisfies «rav-pappa» x w y a) (e : x ≤ u) (k : y ≤ v) :
    (participant «rav-dimi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (satisfies «rav-pappa» u w v a) := by
  refine ⟨by decide, ?_⟩
  simp [satisfies] at h ⊢
  omega

theorem independent : (participant «rav-dimi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬ satisfies «rav-pappa» 6 10 5 10 ∧ ¬ satisfies «rav-pappa» 5 10 6 10 ∧
    satisfies «rav-pappa» 6 10 6 10) := by
  refine ⟨by decide, ?_⟩
  unfold satisfies; decide

end Talmud.FractureMajorities
