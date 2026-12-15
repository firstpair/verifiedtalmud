import VerifiedTalmud.Catalog
/-! 33b:6. The first flag marks a natron vessel, the second that it underwent the usual purging. A natron vessel absorbs so much that nothing makes it fit. The first flag marks material dug from alum, the second a vessel crafted from it. It is a vessel crafted from the excavation of alum. -/
namespace Talmud.NatronVesselNeverPurified
open Catalog

def words : List String := ["א\"ר", "יוסנא", "א\"ר", "אמי", "כלי", "נתר", "אין", "לו", "טהרה", "עולמית", "מאי", "כלי", "נתר", "א\"ר", "יוסי", "בר", "אבין", "כלי", "מחפורת", "של", "צריף"]

abbrev purifiable (natron kashered : Bool) : Bool := !natron && kashered
abbrev isNatronVessel (fromAlum crafted : Bool) : Bool := fromAlum && crafted

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yosana» then decide ((words.drop 1).take 1 = ["יוסנא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 3).take 2 = ["אמי", "כלי"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 14).take 3 = ["יוסי", "בר", "אבין"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rebbi-yosana» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 4).take 6 = ["כלי", "נתר", "אין", "לו", "טהרה", "עולמית"]) ∧
    (purifiable true k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (c : Bool) :
    (inPassage «rebbi-yosana» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 17).take 4 = ["כלי", "מחפורת", "של", "צריף"]) ∧
    (isNatronVessel true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.NatronVesselNeverPurified
