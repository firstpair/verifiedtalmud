import VerifiedTalmud.Catalog
/-! 19a:1–4. Fix the stated forty-seah wave and ordinary produce. Waiting represents the relevant intention, including intent directed toward vessels. Both readings permit that case. Rejection of the suggested precaution supplies a separate novelty. -/
namespace Talmud.WaitingForTheDetachedWave
open Catalog

def paragraph1 : List String := ["כאן", "למעשר", "ומנא", "תימרא", "דחולין", "לא", "בעו", "כוונה", "דתנן", "גל", "שנתלש", "ובו", "ארבעים", "סאה", "ונפל", "על", "האדם", "ועל", "הכלים", "טהורין", "קתני", "אדם", "דומיא", "דכלים", "מה", "כלים", "דלא", "מכווני", "אף", "אדם", "דלא", "מכוין"]
def paragraph2 : List String := ["וממאי", "דלמא", "ביושב", "ומצפה", "אימתי", "יתלש", "הגל", "עסקינן", "וכלים", "דומיא", "דאדם", "מה", "אדם", "דבר", "כוונה", "אף", "כלים", "דמכוין", "להו"]
def paragraph3 : List String := ["וכי", "תימא", "ביושב", "ומצפה", "מאי", "למימרא"]
def paragraph4 : List String := ["סלקא", "דעתך", "אמינא", "ליגזור", "דלמא", "אתי", "למיטבל", "בחרדלית", "של", "גשמים", "א\"נ", "נגזור", "ראשין", "אטו", "כיפין", "קמ\"ל", "דלא", "גזרינן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev purifies (requiresIntent waiting : Bool) := !requiresIntent || waiting

theorem textualCase (w : Bool) :
    ((words.drop 9).take 5 = ["גל", "שנתלש", "ובו", "ארבעים", "סאה"] ∧
     (words.drop 24).take 8 = ["מה", "כלים", "דלא", "מכווני", "אף", "אדם", "דלא", "מכוין"] ∧
     (words.drop 33).take 3 = ["דלמא", "ביושב", "ומצפה"]) ∧
    (purifies true w ≠ purifies false w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    ((words.drop 53).take 4 = ["ביושב", "ומצפה", "מאי", "למימרא"] ∧
     (words.drop 72).take 3 = ["קמ\"ל", "דלא", "גזרינן"]) ∧
    (purifies r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WaitingForTheDetachedWave
