import VerifiedTalmud.Catalog
/-! 24b:20. NARRATIVE Use only the strict ordering entailed by the shoulder comparisons. No actual heights are supplied. -/
namespace Talmud.ShoulderSequence
open Catalog

def chainText : List String := ["ושמא", "תאמר", "אבא", "שאול", "ננס", "הוה", "אבא", "שאול", "ארוך", "בדורו", "הוה", "ורבי", "טרפון", "מגיע", "לכתפו", "ור'", "טרפון", "ארוך", "בדורו", "הוה", "ור\"מ", "מגיע", "לכתפו", "רבי", "מאיר", "ארוך", "בדורו", "הוה", "ורבי", "מגיע", "לכתפו", "רבי", "ארוך", "בדורו", "הוה"]

def chain (h : Person → Nat) :=
  h «rabbi-tarfon» < h «abba-shaul» ∧ h «rabbi-meir» < h «rabbi-tarfon» ∧ h «rabi» < h «rabbi-meir»

theorem endpoints (h : Person → Nat) (a : chain h) : h «rabi» < h «abba-shaul» := by
  obtain ⟨_,_,_⟩ := a
  omega

theorem noTie (h : Person → Nat) (a : chain h) :
    ([h «abba-shaul»,h «rabbi-tarfon»,h «rabbi-meir»,h «rabi»] : List Nat).Nodup := by
  obtain ⟨_,_,_⟩ := a
  simp
  omega

theorem shift (h : Person → Nat) (n : Nat) :
    chain (fun p => h p + n) ↔ chain h := by
  simp [chain]

end Talmud.ShoulderSequence
