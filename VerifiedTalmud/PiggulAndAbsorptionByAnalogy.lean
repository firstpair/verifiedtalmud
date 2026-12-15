import VerifiedTalmud.Catalog
/-! 83a:7–8. The first flag marks an offering likened to the peace offering, the second parts of the same offering. As with peace offerings, the parts of an offering render each other piggul. Just as the meal offering sanctifies what absorbs it, so do all offerings. -/
namespace Talmud.PiggulAndAbsorptionByAnalogy
open Catalog

def paragraph7 : List String := ["שלמים", "מה", "שלמים", "מפגלין", "ומתפגלין", "אף", "כל", "מפגלין", "ומתפגלין"]
def paragraph8 : List String := ["במתניתא", "תנא", "משמיה", "דר'", "עקיבא", "(ויקרא", "ז,", "לז)", "זאת", "התורה", "כו'", "מנחה", "מה", "מנחה", "מקדשת", "בבלוע", "אף", "כל", "מקדשת", "בבלוע"]

def words : List String := paragraph7 ++ paragraph8
abbrev piggulSpreads (peaceLike sameOffering : Bool) : Bool := peaceLike && sameOffering
abbrev sanctifiesAbsorbed (likeMealOffering absorbed : Bool) : Bool := likeMealOffering && absorbed
abbrev teacher : Person := «rabbi-akiva»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 12).take 2 = ["דר'", "עקיבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 5 = ["שלמים", "מה", "שלמים", "מפגלין", "ומתפגלין"]) ∧
    (piggulSpreads true true = true ∧ piggulSpreads p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 20).take 5 = ["מנחה", "מה", "מנחה", "מקדשת", "בבלוע"]) ∧
    (teacher = «rabbi-akiva» ∧ sanctifiesAbsorbed true true = true ∧ sanctifiesAbsorbed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiggulAndAbsorptionByAnalogy
