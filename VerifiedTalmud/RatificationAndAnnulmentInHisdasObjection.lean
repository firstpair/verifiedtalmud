import VerifiedTalmud.Catalog
/-! 78b:6. Read with 79a.1. Inward ratification succeeds while an inward attempt at annulment leaves the vow undecided by that attempt. None marks the absence of an effective decision by this act. Neither inward operation produces the annulled state, represented by some false. -/
namespace Talmud.RatificationAndAnnulmentInHisdasObjection
open Catalog

def words : List String := ["מתיב", "רב", "חסדא", "חומר", "בהקם", "מבהפר", "ובהפר", "מבהקם", "חומר", "בהקם"]

abbrev inward127 (affirm : Bool) := if affirm then some true else none

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 6 = ["מתיב", "רב", "חסדא", "חומר", "בהקם", "מבהפר"]) ∧
    (inward127 true = some true ∧ inward127 false = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 5 = ["חומר", "בהקם", "מבהפר", "ובהפר", "מבהקם"]) ∧
    (inward127 a ≠ some false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RatificationAndAnnulmentInHisdasObjection
