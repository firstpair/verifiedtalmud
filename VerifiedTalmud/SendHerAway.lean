import VerifiedTalmud.Catalog
/-! 65b:11. The flag says whether words of dismissal. Said nothing. -/
namespace Talmud.SendHerAway
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "שלחוה", "שבקוה", "תרכוה", "הרי", "אלו", "יכתבו", "ויתנו", "פטרוה", "פרנסוה", "עשו", "לה", "כנימוס", "עשו", "לה", "כראוי", "לא", "אמר", "כלום"]

abbrev valid4936 (dismissal : Bool) : Bool := dismissal

theorem textualCase  :
    ((words.drop 2).take 7 = ["שלחוה", "שבקוה", "תרכוה", "הרי", "אלו", "יכתבו", "ויתנו"]) ∧
    (valid4936 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 2 = ["פטרוה", "פרנסוה"]) ∧
    (valid4936 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SendHerAway
