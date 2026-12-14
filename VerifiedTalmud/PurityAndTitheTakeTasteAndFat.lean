import VerifiedTalmud.Catalog
/-! 49a:9. The flags mark that purity ceased and that tithes ceased; the number counts lost qualities. The end of purity took away taste and smell, two qualities. The end of tithes took the fat of grain, a third loss. -/
namespace Talmud.PurityAndTitheTakeTasteAndFat
open Catalog

def words : List String := ["ולא", "ירד", "טל", "לברכה", "וניטל", "טעם", "פירות", "וכו'", "תניא", "ר\"ש", "בן", "אלעזר", "אומר", "טהרה", "בטלה", "טעם", "וריח", "מעשר", "ביטל", "שומן", "דגן"]

abbrev lostQualities (purityCeased titheCeased : Bool) : Nat := (if purityCeased then 2 else 0) + (if titheCeased then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 9).take 4 = ["ר\"ש", "בן", "אלעזר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 13).take 4 = ["טהרה", "בטלה", "טעם", "וריח"]) ∧
    (lostQualities true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 17).take 4 = ["מעשר", "ביטל", "שומן", "דגן"]) ∧
    (lostQualities true true = 3 ∧ lostQualities false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PurityAndTitheTakeTasteAndFat
