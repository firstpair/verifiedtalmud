import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 87a:9. In the exchange with Abbahu, distinguish a divine referent from a judge, and forgiveness without another step from the need for judgment. Require both premises for a conflict with the stated rule. Test the effect of changing the referent alone. This isolates the response in the paragraph without claiming that a judgment alone effects atonement. -/
namespace Talmud.TheJudgeInTheReplyToYosef
open Catalog

def words : List String := ["עבירות", "שבין", "אדם", "למקום", "וכו'", "רמי", "ליה", "רב", "יוסף", "בר", "חבו", "לרבי", "אבהו", "עבירות", "שבין", "אדם", "לחבירו", "אין", "יוה\"כ", "מכפר", "והא", "כתיב", "(שמואל", "א", "ב,", "כה)", "אם", "יחטא", "איש", "לאיש", "ופללו", "אלהים", "מאן", "אלהים", "דיינא"]


def objection (divine alone : Bool) := divine && alone

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-bar-havu» then decide ((words.drop 7).take 4 = ["רב", "יוסף", "בר", "חבו"]) else
  if p = «rabbi-abahu» then decide ((words.drop 11).take 2 = ["לרבי", "אבהו"]) else
  false

theorem twoAssumptions (d a : Bool) :
    (inPassage «rav-yosef-bar-havu» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 5).take 8 = ["רמי", "ליה", "רב", "יוסף", "בר", "חבו", "לרבי", "אבהו"] ∧
     (words.drop 13).take 7 = ["עבירות", "שבין", "אדם", "לחבירו", "אין", "יוה\"כ", "מכפר"] ∧
     (words.drop 26).take 6 = ["אם", "יחטא", "איש", "לאיש", "ופללו", "אלהים"]) ∧
    ((objection d true ≠ objection d false ↔ d = true) ∧ (objection true a ≠ objection false a ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

theorem readingAsJudge (a : Bool) :
    (inPassage «rav-yosef-bar-havu» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 30).take 5 = ["ופללו", "אלהים", "מאן", "אלהים", "דיינא"]) ∧
    (objection false a = false ∧ objection true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheJudgeInTheReplyToYosef
