import VerifiedTalmud.Catalog
/-! 99a:23. Rabbi Akiva. Yes. -/
namespace Talmud.RabbiAkivaSays
open Catalog

def words : List String := ["רבי", "עקיבא", "אומר"]

abbrev says4597 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 2 = ["רבי", "עקיבא"]) ∧
    (says4597 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 1 = ["אומר"]) ∧
    (says4597 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiAkivaSays
