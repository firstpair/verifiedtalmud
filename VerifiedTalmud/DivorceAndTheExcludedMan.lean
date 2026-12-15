import VerifiedTalmud.Catalog
/-! 82b:1–3. Confine the comparison to the specified restriction and assume no independent impediment. Track reservation of marital authority as their objection. The next question about an explicit exception remains open. -/
namespace Talmud.DivorceAndTheExcludedMan
open Catalog

def paragraph1 : List String := ["שר\"א", "מתיר", "לכל", "אדם", "חוץ", "מאותו", "האיש", "וחכמים", "אוסרים"]
def paragraph2 : List String := ["מאי", "טעמא", "דר\"א", "מידי", "דהוה", "אכל", "תנאי", "דעלמא", "ורבנן", "כל", "תנאי", "דעלמא", "לא", "שייר", "ליה", "בגט", "הכא", "שייר", "לה", "בגט"]
def paragraph3 : List String := ["ומתני'", "דאוקימנא", "בחוץ", "מאי", "טעמא", "דר\"א"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev mayMarry (eliezer excluded : Bool) := eliezer && !excluded
abbrev likeOrdinary (reserves : Bool) := !reserves

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 1 = ["שר\"א"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 9 = ["שר\"א", "מתיר", "לכל", "אדם", "חוץ", "מאותו", "האיש", "וחכמים", "אוסרים"]) ∧
    (mayMarry true e ≠ mayMarry false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 5 = ["מידי", "דהוה", "אכל", "תנאי", "דעלמא"] ∧
     (words.drop 18).take 11 = ["כל", "תנאי", "דעלמא", "לא", "שייר", "ליה", "בגט", "הכא", "שייר", "לה", "בגט"] ∧
     (words.drop 29).take 6 = ["ומתני'", "דאוקימנא", "בחוץ", "מאי", "טעמא", "דר\"א"]) ∧
    (likeOrdinary false = true ∧ likeOrdinary true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DivorceAndTheExcludedMan
