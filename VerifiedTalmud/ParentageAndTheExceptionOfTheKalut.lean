import VerifiedTalmud.Catalog
/-! 78b:1. The question excludes a possible conception with a disqualified sire. The supplied case distinguishes biological possibility from ritual status. In the exceptional case of the non-cloven animal born to permitted parents the passage grants conception. The example then depends on disqualification under Rabbi Shimon. -/
namespace Talmud.ParentageAndTheExceptionOfTheKalut
open Catalog

def words : List String := ["דאיעבר", "מקלוט", "כר'", "שמעון"]

abbrev conflict499 (canConceive disqualified : Bool) := canConceive && disqualified

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 2 = ["דאיעבר", "מקלוט"]) ∧
    (conflict499 true true = true ∧ conflict499 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 2 = ["כר'", "שמעון"]) ∧
    (conflict499 true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ParentageAndTheExceptionOfTheKalut
