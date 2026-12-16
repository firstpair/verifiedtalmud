import VerifiedTalmud.Catalog
/-! 86a:1. The suggestion continues Rav Nahman’s words on 85b. The daughter inherited her mother’s claim. A later inheritance from her father is a separate event. The daughter acts on the suggestion. The calculation concerns the underlying obligation, without estimating any future estate. -/
namespace Talmud.ForgivingTheInheritedKetuba
open Catalog

def words : List String := ["תיזיל", "ותיחלה", "לכתובתה", "דאמה", "לגבי", "אבוה", "ותירתה", "מיניה", "שמעה", "אזלה", "אחילתה"]

abbrev balance667 (debt forgiven : Nat) := debt - forgiven

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 2 = ["תיזיל", "ותיחלה"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 6 = ["תיזיל", "ותיחלה", "לכתובתה", "דאמה", "לגבי", "אבוה"]) ∧
    (balance667 d d = 0) := by
  refine ⟨by decide, ?_⟩
  unfold balance667
  omega

theorem consequence (d w : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 3 = ["שמעה", "אזלה", "אחילתה"]) ∧
    (w ≤ d → balance667 d w + w = d) := by
  refine ⟨by decide, ?_⟩
  unfold balance667
  omega

end Talmud.ForgivingTheInheritedKetuba
