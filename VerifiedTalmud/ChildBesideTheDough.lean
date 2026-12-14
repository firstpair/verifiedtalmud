import VerifiedTalmud.Catalog
/-! 86a:18. The first flag selects Rabbi Meir’s view, the second says the dough was presumed pure. The Rabbis rule it impure, since children usually pat dough. Most children pat dough and some do not; that minority, joined to the dough’s presumption of purity, outweighs the majority. This shows Rabbi Meir takes the minority into account. -/
namespace Talmud.ChildBesideTheDough
open Catalog

def words : List String := ["דתנן", "תינוק", "שנמצא", "בצד", "העיסה", "ובצק", "בידו", "רבי", "מאיר", "מטהר", "וחכמים", "מטמאין", "מפני", "שדרכו", "של", "תינוק", "לטפח", "ואמרינן", "מאי", "טעמא", "דרבי", "מאיר", "קסבר", "רוב", "תינוקות", "מטפחין", "ומיעוט", "אין", "מטפחין", "ועיסה", "זו", "בחזקת", "טהרה", "עומדת"]

abbrev doughPure (meirView presumedPure : Bool) : Bool := meirView && presumedPure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 3 = ["רבי", "מאיר", "מטהר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 5 = ["רבי", "מאיר", "מטהר", "וחכמים", "מטמאין"]) ∧
    (doughPure false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 6 = ["רוב", "תינוקות", "מטפחין", "ומיעוט", "אין", "מטפחין"]) ∧
    (doughPure true true = true ∧ doughPure m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ChildBesideTheDough
