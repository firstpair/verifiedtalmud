import VerifiedTalmud.Catalog
/-! 13b:12. Yes. Rav Ashi said. -/
namespace Talmud.RatherRavAshiSaid
open Catalog

def words : List String := ["אלא", "א\"ר", "אשי"]

abbrev ashi4199 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["א\"ר", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 1 = ["אלא"]) ∧
    (ashi4199 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 1).take 2 = ["א\"ר", "אשי"]) ∧
    (ashi4199 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RatherRavAshiSaid
