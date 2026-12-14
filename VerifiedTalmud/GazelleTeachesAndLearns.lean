import VerifiedTalmud.Catalog
/-! 28a:3–4. The verse juxtaposes them with disqualified offerings. The teacher is Rabbi Elazar HaKappar, whose name is abbreviated in the text and is not linked. The second flag marks a bird, whose slaughter rests on the words of the scribes. -/
namespace Talmud.GazelleTeachesAndLearns
open Catalog

def paragraph3 : List String := ["הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "ר\"א", "הקפר", "ברבי", "אומר", "מה", "ת\"ל", "(דברים", "יב,", "כב)", "אך", "כאשר", "יאכל", "את", "הצבי", "וגו'", "וכי", "מה", "למדנו", "מצבי", "ואיל", "מעתה"]
def paragraph4 : List String := ["הרי", "זה", "בא", "ללמד", "ונמצא", "למד", "מקיש", "צבי", "ואיל", "לפסולי", "המוקדשין", "מה", "פסולי", "המוקדשין", "בשחיטה", "אף", "צבי", "ואיל", "בשחיטה", "ועוף", "אין", "לו", "שחיטה", "מדברי", "תורה", "אלא", "מדברי", "סופרים"]

def words : List String := paragraph3 ++ paragraph4
abbrev needsSlaughter (juxtaposedToOfferings offeringsNeedSlaughter : Bool) := juxtaposedToOfferings && offeringsNeedSlaughter
abbrev torahSlaughter (requiresSlaughter bird : Bool) := requiresSlaughter && !bird

theorem textualCase (j o : Bool) :
    ((words.drop 38).take 8 = ["מה", "פסולי", "המוקדשין", "בשחיטה", "אף", "צבי", "ואיל", "בשחיטה"]) ∧
    (needsSlaughter j o = true ↔ j = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases o <;> decide

theorem consequence (b : Bool) :
    ((words.drop 46).take 9 = ["ועוף", "אין", "לו", "שחיטה", "מדברי", "תורה", "אלא", "מדברי", "סופרים"]) ∧
    (torahSlaughter true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GazelleTeachesAndLearns
