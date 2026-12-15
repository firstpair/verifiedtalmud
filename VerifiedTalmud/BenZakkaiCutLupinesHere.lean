import VerifiedTalmud.Catalog
/-! 34a:1. The first flag says ben Zakkai (Rabban Yoḥanan ben Zakkai) cut lupines here, the second that they were teruma lupines. Teruma handled there shows the spot was pure. The first flag says the ground was hard, the second that a corpse was found. Where hard he declared it pure; where soft he marked it. -/
namespace Talmud.BenZakkaiCutLupinesHere
open Catalog

def words : List String := ["ואית", "להו", "צערא", "לכהנים", "לאקופי", "אמר", "איכא", "איניש", "דידע", "דאיתחזק", "הכא", "טהרה", "א\"ל", "ההוא", "סבא", "כאן", "קיצץ", "בן", "זכאי", "תורמסי", "תרומה", "עבד", "איהו", "נמי", "הכי", "כל", "היכא", "דהוה", "קשי", "טהריה", "וכל", "היכא", "דהוה", "רפי", "צייניה"]

abbrev declaredPure (hardGround corpseFound : Bool) : Bool := hardGround && !corpseFound
abbrev safeForTeruma (benZakkaiCut terumaUsed : Bool) : Bool := benZakkaiCut && terumaUsed

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 17).take 2 = ["בן", "זכאי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 15).take 6 = ["כאן", "קיצץ", "בן", "זכאי", "תורמסי", "תרומה"]) ∧
    (safeForTeruma true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 25).take 5 = ["כל", "היכא", "דהוה", "קשי", "טהריה"]) ∧
    (declaredPure h false = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BenZakkaiCutLupinesHere
