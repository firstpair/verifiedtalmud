import VerifiedTalmud.Catalog
/-! 23b:3–4. The flag marks concern that he may die at any moment. Rabbi Meir, named only by abbreviation in the paragraph, is not modeled. -/
namespace Talmud.ConcernForDeath
open Catalog

def paragraph3 : List String := ["ורמינן", "עלה", "הרי", "זה", "גיטיך", "שעה", "אחת", "קודם", "מיתתי", "אסורה", "לאכול", "בתרומה", "מיד"]
def paragraph4 : List String := ["ואמר", "אביי", "לא", "קשיא", "הא", "ר\"מ", "דלא", "חייש", "למיתה", "הא", "רבי", "יהודה", "דחייש", "למיתה"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayEat (concernedForDeath : Bool) := !concernedForDeath
abbrev concerned (p : Person) : Option Bool := if p = «rabbi-yehudah-b-ilai» then some true else none

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 13).take 2 = ["ואמר", "אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 4 = ["אסורה", "לאכול", "בתרומה", "מיד"]) ∧
    (mayEat c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 5 = ["הא", "רבי", "יהודה", "דחייש", "למיתה"]) ∧
    (concerned «rabbi-yehudah-b-ilai» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConcernForDeath
