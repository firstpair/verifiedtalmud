import VerifiedTalmud.Catalog
/-! 64b:21. Rav Sheshet speaks in the name of Rabbi Elazar ben Azarya; the model records, for each speaker in this paragraph, whose name he cites. The only source cited is Rabbi Elazar ben Azarya: any authority returned by the model is he. -/
namespace Talmud.ShesetInTheNameOfElazarBenAzarya
open Catalog

def words : List String := ["אמר", "רב", "ששת", "משום", "רבי", "אלעזר", "בן", "עזריה"]

abbrev citesInNameOf (p : Person) : Option Person := if p = «rav-sheshet» then some «rabbi-elazar-b-azaryah» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 3).take 5 = ["משום", "רבי", "אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 0).take 4 = ["אמר", "רב", "ששת", "משום"]) ∧
    (citesInNameOf «rav-sheshet» = some «rabbi-elazar-b-azaryah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 3).take 5 = ["משום", "רבי", "אלעזר", "בן", "עזריה"]) ∧
    (∀ p q : Person, citesInNameOf p = some q → q = «rabbi-elazar-b-azaryah») := by
  refine ⟨by decide, ?_⟩
  intro p q h
  unfold citesInNameOf at h
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

end Talmud.ShesetInTheNameOfElazarBenAzarya
