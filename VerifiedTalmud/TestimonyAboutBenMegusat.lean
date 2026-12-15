import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 79b:6. Order the witness, the man in Jerusalem and the authority whose position the incident supports. Track acquired status and the brothers’ performance of levirate marriage, without extending to congenital cases. -/
namespace Talmud.TestimonyAboutBenMegusat
open Catalog

def words : List String := ["העיד", "ר'", "יהושע", "בן", "בתירא", "על", "בן", "מגוסת", "שהיה", "בירושלים", "סריס", "אדם", "ויבמו", "את", "אשתו", "לקיים", "דברי", "ר\"ע"]

abbrev roles := [«rabbi-yehoshua-ben-beteira»,«ben-megusat»,«rabbi-akiva»]
abbrev confirms (acquired performed : Bool) := acquired && performed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-ben-beteira» then decide ((words.drop 1).take 4 = ["ר'", "יהושע", "בן", "בתירא"]) else
  if p = «ben-megusat» then decide ((words.drop 6).take 2 = ["בן", "מגוסת"]) else
  if p = «rabbi-akiva» then decide ((words.drop 17).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-ben-beteira» = true ∧
     inPassage «ben-megusat» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 8 = ["העיד", "ר'", "יהושע", "בן", "בתירא", "על", "בן", "מגוסת"] ∧
     (words.drop 15).take 3 = ["לקיים", "דברי", "ר\"ע"]) ∧
    (roles.head? = some «rabbi-yehoshua-ben-beteira» ∧ roles.drop 1 = [«ben-megusat»,«rabbi-akiva»] ∧ «rabbi-yehoshua-ben-beteira» ≠ «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a p : Bool) :
    (inPassage «rabbi-yehoshua-ben-beteira» = true ∧
     inPassage «ben-megusat» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 5 = ["סריס", "אדם", "ויבמו", "את", "אשתו"]) ∧
    (confirms a p = false ↔ a = false ∨ p = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

end Talmud.TestimonyAboutBenMegusat
