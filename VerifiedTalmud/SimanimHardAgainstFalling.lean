import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 51b:12. The first flag marks an organ that needs inspection after a fall unless shown otherwise, the second that it is hard and resists the fall. The windpipe and gullet are hard against a fall, so they need no inspection. -/
namespace Talmud.SimanimHardAgainstFalling
open Catalog

def words : List String := ["א\"ל", "הונא", "מר", "בר", "בריה", "דרב", "נחמיה", "לרב", "אשי", "סימנין", "מאי", "א\"ל", "סימנין", "קשין", "הן", "אצל", "נפילה"]

abbrev needsInspection (organ hard : Bool) := organ && !hard

def inPassage (p : Person) : Bool :=
  if p = «huna-mar-grandson-of-rav-nehemya» then decide ((words.drop 1).take 6 = ["הונא", "מר", "בר", "בריה", "דרב", "נחמיה"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (o h : Bool) :
    (inPassage «huna-mar-grandson-of-rav-nehemya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 9).take 2 = ["סימנין", "מאי"]) ∧
    (needsInspection o h = true ↔ (o = true ∧ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases h <;> decide

theorem consequence (o : Bool) :
    (inPassage «huna-mar-grandson-of-rav-nehemya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 5 = ["סימנין", "קשין", "הן", "אצל", "נפילה"]) ∧
    (needsInspection o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SimanimHardAgainstFalling
