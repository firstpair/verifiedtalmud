import VerifiedTalmud.Catalog
/-! 24a:13. A true flag marks the scholars of the Land of Israel and a false flag those of Babylonia. The contrast in the exposition follows the place alone. -/
namespace Talmud.OilAndOliveScholars
open Catalog

def words : List String := ["(זכריה", "יא,", "יג)", "ויאמר", "(אלי)", "אלה", "[שני]", "בני", "היצהר", "העומדים", "וגו'", "ושנים", "זיתים", "עליה", "יצהר", "אמר", "רבי", "יצחק", "אלו", "ת\"ח", "שבא\"י", "שנוחין", "זה", "לזה", "בהלכה", "כשמן", "זית", "ושנים", "זיתים", "עליה", "אלו", "ת\"ח", "שבבבל", "שמרורין", "זה", "לזה", "בהלכה", "כזית"]

abbrev pleasant (israel : Bool) := israel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 17).take 1 = ["יצחק"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 21).take 6 = ["שנוחין", "זה", "לזה", "בהלכה", "כשמן", "זית"]) ∧
    (pleasant i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 33).take 5 = ["שמרורין", "זה", "לזה", "בהלכה", "כזית"]) ∧
    (pleasant a ≠ pleasant b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OilAndOliveScholars
