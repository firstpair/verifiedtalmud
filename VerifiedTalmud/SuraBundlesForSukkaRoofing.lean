import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13b:2. The flags mark that the bundle is bound and that it is bound only for counting. A bundle bound for counting may be used. It serves only for counting at sale, not as a bundle; unbound reeds are fit anyway. -/
namespace Talmud.SuraBundlesForSukkaRoofing
open Catalog

def words : List String := ["דרש", "מרימר", "הני", "איסורייתא", "דסורא", "מסככין", "בהו", "אע\"ג", "דאגדן", "למנינא", "בעלמא", "הוא", "דאגדן"]

abbrev mayRoof (bound forCounting : Bool) : Bool := !bound || forCounting

def inPassage (p : Person) : Bool :=
  if p = «mareimar» then decide ((words.drop 0).take 2 = ["דרש", "מרימר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «mareimar» = true ∧
     (words.drop 2).take 5 = ["הני", "איסורייתא", "דסורא", "מסככין", "בהו"]) ∧
    (mayRoof true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «mareimar» = true ∧
     (words.drop 9).take 4 = ["למנינא", "בעלמא", "הוא", "דאגדן"]) ∧
    (mayRoof false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SuraBundlesForSukkaRoofing
