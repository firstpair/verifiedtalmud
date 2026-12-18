import VerifiedTalmud.Catalog
/-! 50a:18. Three terms are stated for the Yom Kippur bull and goat, to be matched by verbal analogy. Skin, flesh and dung. -/
namespace Talmud.SkinFleshAndDung
open Catalog

def words : List String := ["ותניא", "רבי", "אומר", "נאמר", "כאן", "עור", "ובשר", "[ופרש]"]

abbrev terms2413 : List String := ["skin","flesh","dung"]

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["ותניא", "רבי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 3 = ["ותניא", "רבי", "אומר"]) ∧
    (terms2413.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 3).take 5 = ["נאמר", "כאן", "עור", "ובשר", "[ופרש]"]) ∧
    (terms2413.contains "dung" = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SkinFleshAndDung
