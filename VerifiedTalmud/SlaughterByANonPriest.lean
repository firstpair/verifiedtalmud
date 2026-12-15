import VerifiedTalmud.Catalog
/-! 27a:1–2. Stage 0 is slaughter, stage 1 receiving the blood and onward; the flag marks a priest. Slaughter by a non-priest is valid, as Rav Shimi bar Ashi reports. From the receiving of the blood onward the service requires a priest. -/
namespace Talmud.SlaughterByANonPriest
open Catalog

def paragraph1 : List String := ["האי", "מיבעי", "ליה", "לגופיה", "אמר", "רב", "שימי", "בר", "אשי", "אשכחתיה", "לאביי", "דהוה", "מסבר", "ליה", "לבריה", "(ויקרא", "א,", "ה)", "ושחט", "שחיטה", "בזר", "כשירה", "וכי", "מאין", "באת", "מכלל", "שנאמר", "(במדבר", "יח,", "ז)", "ואתה", "ובניך", "אתך", "תשמרו", "את", "כהונתכם", "שומע", "אני", "אפילו", "שחיטה"]
def paragraph2 : List String := ["ת\"ל", "(ויקרא", "א,", "ה)", "ושחט", "את", "בן", "הבקר", "לפני", "ה'", "והקריבו", "בני", "אהרן", "הכהנים", "את", "הדם", "מקבלה", "ואילך", "מצות", "כהונה", "(ויקרא", "א,", "ד)", "וסמך", "ידו", "ושחט", "לימד", "על", "השחיטה", "שכשירה", "בזר"]

def words : List String := paragraph1 ++ paragraph2
abbrev validBy (priest : Bool) (stage : Nat) : Bool := priest || decide (stage = 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 4).take 5 = ["אמר", "רב", "שימי", "בר", "אשי"]) else
  if p = «abaye» then decide ((words.drop 10).take 1 = ["לאביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 19).take 3 = ["שחיטה", "בזר", "כשירה"]) ∧
    (validBy false 0 = true ∧ validBy p 0 = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 56).take 4 = ["מקבלה", "ואילך", "מצות", "כהונה"]) ∧
    (validBy false 1 = false ∧ validBy true 1 = true ∧ validBy p 1 = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SlaughterByANonPriest
