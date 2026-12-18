import VerifiedTalmud.Catalog
/-! 25b:18. The flags say whether the potter is leaving and the ḥaver entering. Potter leaving, ḥaver entering. -/
namespace Talmud.ModiimInsideOrOutside
open Catalog

def words : List String := ["גמ׳", "תנא", "מודיעים", "פעמים", "כלפנים", "פעמים", "כלחוץ", "כיצד", "קדר", "יוצא", "וחבר", "נכנס", "כלפנים", "שניהן", "נכנסין"]

abbrev inside2854 (potterLeaves haverEnters : Bool) : Bool := potterLeaves && haverEnters

theorem textualCase  :
    ((words.drop 2).take 5 = ["מודיעים", "פעמים", "כלפנים", "פעמים", "כלחוץ"]) ∧
    (inside2854 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["קדר", "יוצא", "וחבר", "נכנס", "כלפנים"]) ∧
    (inside2854 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ModiimInsideOrOutside
