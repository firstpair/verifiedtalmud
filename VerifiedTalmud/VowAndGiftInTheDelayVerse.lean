import VerifiedTalmud.Catalog
/-! 5b:2–4. Compare only original vows and voluntary offerings before and after the analogy. Encode the initial exclusion in this exposition. Later paragraphs examine which replacements it means. -/
namespace Talmud.VowAndGiftInTheDelayVerse
open Catalog

def paragraph2 : List String := ["מנהני", "מילי", "דתנו", "רבנן", "(דברים", "כג,", "כב)", "כי", "תדור", "נדר", "אין", "לי", "אלא", "נדר", "נדבה", "מנין"]
def paragraph3 : List String := ["נאמר", "כאן", "נדר", "ונאמר", "להלן", "(ויקרא", "ז,", "טז)", "אם", "נדר", "או", "נדבה", "מה", "להלן", "נדבה", "עמו", "אף", "כאן", "נדבה", "עמו"]
def paragraph4 : List String := ["(דברים", "כג,", "כב)", "לה", "אלהיך", "אלו", "הדמין", "הערכין", "והחרמין", "וההקדשות", "(דברים", "כג,", "כב)", "לא", "תאחר", "לשלמו", "הוא", "ולא", "חילופיו", "(דברים", "כג,", "כב)", "כי", "דרוש", "ידרשנו", "אלו", "חטאות", "ואשמות", "עולות", "ושלמים"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev covered (analogy gift replacement : Bool) := (!gift || analogy) && !replacement

theorem textualCase (g : Bool) :
    ((words.drop 7).take 3 = ["כי", "תדור", "נדר"] ∧
     (words.drop 24).take 12 = ["אם", "נדר", "או", "נדבה", "מה", "להלן", "נדבה", "עמו", "אף", "כאן", "נדבה", "עמו"]) ∧
    (covered false g false ≠ covered true g false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    ((words.drop 49).take 6 = ["לא", "תאחר", "לשלמו", "הוא", "ולא", "חילופיו"]) ∧
    (covered true g true = false ∧ covered true g false = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.VowAndGiftInTheDelayVerse
