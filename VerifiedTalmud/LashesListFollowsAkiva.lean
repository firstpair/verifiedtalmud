import VerifiedTalmud.Catalog
/-! 13a:14. A true flag marks one liable to a court-imposed death. The Mishna lists those liable to excision and not these. The omission matches Rabbi Akiva’s view, whose baraita begins at the end of the paragraph. -/
namespace Talmud.LashesListFollowsAkiva
open Catalog

def words : List String := ["גמ׳", "חייבי", "כריתות", "קא", "תני", "חייבי", "מיתות", "ב\"ד", "לא", "קתני", "מתני׳", "מני", "רבי", "עקיבא", "היא", "דתניא", "אחד", "חייבי", "כריתות", "ואחד", "חייבי", "מיתות", "בית", "דין"]

abbrev listed (courtDeath : Bool) := !courtDeath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 12).take 3 = ["רבי", "עקיבא", "היא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 6 = ["חייבי", "כריתות", "קא", "תני", "חייבי", "מיתות"]) ∧
    (listed d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 5 = ["מתני׳", "מני", "רבי", "עקיבא", "היא"]) ∧
    (listed true = false ∧ listed false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LashesListFollowsAkiva
