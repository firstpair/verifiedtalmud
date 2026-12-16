import VerifiedTalmud.Catalog
/-! 17b:1–2. Use six handbreadths per cubit for the four-cubit opinion and three handbreadths for air. Two handbreadths of each fall short separately yet reach the rival four-handbreadth distance. Rabba challenges the rival view by replacing a mixed span with the same width of unfit roofing. A pure distance test cannot distinguish them. -/
namespace Talmud.SeparateMeasuresOrOneGap
open Catalog

def paragraph1 : List String := ["משום", "שיעורא", "ולאו", "שיעורא", "הוא", "האי", "לאו", "שיעורא", "הוא", "כיון", "דלא", "שוו", "שיעורייהו", "להדדי", "לא", "מצטרפי"]
def paragraph2 : List String := ["אלא", "לדידכו", "דאמריתו", "שיעור", "משום", "הפלגה", "מה", "לי", "איתפלג", "בסכך", "פסול", "מה", "לי", "אתפלג", "בסכך", "פסול", "ואויר"]

def words : List String := paragraph1 ++ paragraph2
abbrev distinct289 (roof gap : Nat) := 24 ≤ roof ∨ 3 ≤ gap
abbrev distance289 (roof gap : Nat) := 4 ≤ roof + gap

theorem textualCase  :
    ((words.drop 9).take 7 = ["כיון", "דלא", "שוו", "שיעורייהו", "להדדי", "לא", "מצטרפי"]) ∧
    (¬ distinct289 2 2 ∧ distance289 2 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r g : Nat) :
    ((words.drop 22).take 11 = ["מה", "לי", "איתפלג", "בסכך", "פסול", "מה", "לי", "אתפלג", "בסכך", "פסול", "ואויר"]) ∧
    (distance289 r g ↔ distance289 (r+g) 0) := by
  refine ⟨by decide, ?_⟩
  unfold distance289
  omega

end Talmud.SeparateMeasuresOrOneGap
