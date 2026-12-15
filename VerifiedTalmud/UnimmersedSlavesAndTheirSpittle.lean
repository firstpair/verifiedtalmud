import VerifiedTalmud.Catalog
/-! 57a:14. The first flag marks circumcision, the second immersion. Rabba cites the baraita in his objection: without immersion the conversion is not complete and they keep the status of gentiles. Plain Rabba, who objects to Rav Naḥman, is taken to be Rabba bar Naḥmani. The flags are as before. The baraita goes on to rule on their spittle and treading (completed in the next paragraph); the model makes them impure exactly when the status of gentiles holds. -/
namespace Talmud.UnimmersedSlavesAndTheirSpittle
open Catalog

def words : List String := ["איתיביה", "רבה", "לר\"נ", "הלוקח", "עבדים", "מן", "העובדי", "כוכבים", "שמלו", "ולא", "טבלו", "וכן", "בני", "השפחות", "שמלו", "ולא", "טבלו", "רוקן", "ומדרסן"]

abbrev gentileStatus (circumcised immersed : Bool) : Bool := !(circumcised && immersed)
abbrev spittleImpure (circumcised immersed : Bool) : Bool := gentileStatus circumcised immersed

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["איתיביה", "רבה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 3 = ["שמלו", "ולא", "טבלו"]) ∧
    (gentileStatus true false = true ∧ gentileStatus true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 17).take 2 = ["רוקן", "ומדרסן"]) ∧
    (spittleImpure true i = !i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.UnimmersedSlavesAndTheirSpittle
