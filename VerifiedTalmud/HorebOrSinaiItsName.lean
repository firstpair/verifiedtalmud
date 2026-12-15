import VerifiedTalmud.Catalog
/-! 89b:1. Horeb; Sinai is one of its descriptive names, because hatred descended on the nations there. Its name is Mount Sinai, and it is called Horeb because destruction descended on the nations there; the first flag marks his view. -/
namespace Talmud.HorebOrSinaiItsName
open Catalog

def words : List String := ["שפרו", "ורבו", "עליה", "ישראל", "מדבר", "סיני", "שירדה", "שנאה", "לעכו\"ם", "עליו", "ומה", "שמו", "חורב", "שמו", "ופליגא", "דר'", "אבהו", "דא\"ר", "אבהו", "הר", "סיני", "שמו", "ולמה", "נקרא", "הר", "חורב", "שירדה", "חורבה", "לעכו\"ם", "עליו:"]

abbrev nameOf (abbahuView askingTrueName : Bool) : String := if askingTrueName then (if abbahuView then "Sinai" else "Horeb") else "both"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 16).take 1 = ["אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 10).take 4 = ["ומה", "שמו", "חורב", "שמו"]) ∧
    (nameOf false true = "Horeb" ∧ nameOf false false = "both") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 19).take 3 = ["הר", "סיני", "שמו"]) ∧
    (nameOf true true = "Sinai" ∧ nameOf true true ≠ nameOf false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HorebOrSinaiItsName
