import VerifiedTalmud.Catalog
/-! 12a:9. The spring is a symbol of continuity in the baraita. This represents the symbolism without predicting the length of a reign. The abbreviated Hebrew uses the title and a pronoun. The aligned quotation of I Kings 1 identifies the speaker as David and the son as Solomon. -/
namespace Talmud.TheAnointingAtGihon
open Catalog

def words : List String := ["ת\"ר", "אין", "מושחים", "את", "המלכים", "אלא", "על", "המעיין", "כדי", "שתמשך", "מלכותם", "שנא'", "(מלכים", "א", "א,", "לג)", "ויאמר", "המלך", "להם", "קחו", "עמכם", "את", "עבדי", "אדוניכם", "[וגו']", "והורדתם", "אותו", "אל", "גחון"]

abbrev setting422 (spring : Bool) := if spring then some "continuity" else none
abbrev journey422 := («king-david», «king-solomon», "Gihon")

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 17).take 1 = ["המלך"]) else
  if p = «king-solomon» then decide ((words.drop 26).take 1 = ["אותו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 1).take 10 = ["אין", "מושחים", "את", "המלכים", "אלא", "על", "המעיין", "כדי", "שתמשך", "מלכותם"]) ∧
    (setting422 s = some "continuity" ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 16).take 3 = ["ויאמר", "המלך", "להם"] ∧
     (words.drop 25).take 4 = ["והורדתם", "אותו", "אל", "גחון"]) ∧
    (journey422.1 = «king-david» ∧ journey422.2.1 = «king-solomon» ∧ journey422.2.2 = "Gihon") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAnointingAtGihon
