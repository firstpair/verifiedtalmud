import VerifiedTalmud.Catalog
/-! 86a:4–5. The first flag marks a victim already in the abductor’s custody, as a son is with his father, the second the Rabbis’ view (Rabbi Yehuda disagrees in the mishna). The Rabbis exempt the father. Abaye reads “if a man be found” to exclude one already found with the abductor; a son is found with his father. -/
namespace Talmud.AbductingOnesOwnSon
open Catalog

def paragraph4 : List String := ["הגונב", "בנו:", "מאי", "טעמא", "דרבנן"]
def paragraph5 : List String := ["אמר", "אביי", "דאמר", "קרא", "(דברים", "כד,", "ז)", "כי", "ימצא", "פרט", "למצוי"]

def words : List String := paragraph4 ++ paragraph5
abbrev abductorLiable (alreadyInHisCustody followsRabbis : Bool) : Bool := !(alreadyInHisCustody && followsRabbis)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["הגונב", "בנו:", "מאי", "טעמא", "דרבנן"]) ∧
    (abductorLiable true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 12).take 4 = ["כי", "ימצא", "פרט", "למצוי"]) ∧
    (abductorLiable true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbductingOnesOwnSon
