import VerifiedTalmud.Catalog
/-! 18b:1–2. Assume a partial admission that could reflect delay. Model reluctance to deny as removing the voluntary-return exemption. Leave the namesakes unnumbered. The Sages treat the admission as voluntary where the debtor would have dared to deny everything. -/
namespace Talmud.TheCreditorsSonAndThePartialAdmission
open Catalog

def paragraph1 : List String := ["ובכולה", "בעי", "דלודי", "ליה", "והאי", "דלא", "אודי", "ליה", "כי", "היכי", "דלישתמיט", "ליה", "וסבר", "עד", "דהוה", "לי", "זוזי", "ופרענא", "ליה", "ורחמנא", "אמר", "רמי", "שבועה", "עליה", "כי", "היכי", "דלודי", "ליה", "בכוליה"]
def paragraph2 : List String := ["רבי", "אליעזר", "בן", "יעקב", "סבר", "לא", "שנא", "בו", "ולא", "שנא", "בבנו", "אינו", "מעיז", "והלכך", "לאו", "משיב", "אבידה", "הוי", "ורבנן", "סברי", "בו", "הוא", "דאינו", "מעיז", "אבל", "בבנו", "מעיז", "ומדלא", "העיז", "משיב", "אבידה", "הוי:"]

def words : List String := paragraph1 ++ paragraph2
abbrev wouldDeny (sages son : Bool) := sages && son
abbrev oath (sages son : Bool) := !(wouldDeny sages son)

theorem textualCase (c : Bool) :
    ((words.drop 19).take 10 = ["ורחמנא", "אמר", "רמי", "שבועה", "עליה", "כי", "היכי", "דלודי", "ליה", "בכוליה"] ∧
     (words.drop 29).take 13 = ["רבי", "אליעזר", "בן", "יעקב", "סבר", "לא", "שנא", "בו", "ולא", "שנא", "בבנו", "אינו", "מעיז"]) ∧
    (oath false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 47).take 14 = ["ורבנן", "סברי", "בו", "הוא", "דאינו", "מעיז", "אבל", "בבנו", "מעיז", "ומדלא", "העיז", "משיב", "אבידה", "הוי:"]) ∧
    (oath true c ≠ oath false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheCreditorsSonAndThePartialAdmission
