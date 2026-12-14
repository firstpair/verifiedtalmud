import VerifiedTalmud.Catalog
/-! 120b:1–3. The first flag marks Rabbi Yose’s prohibition. The first tanna permits it, and from this the Gemara infers that Rabbi Shimon ben Nannas permits causing a fire to go out. The limitation is taught by the school of Rabbi Yannai. A lamp left there on purpose makes the board a base for a forbidden object. -/
namespace Talmud.IndirectExtinguishing
open Catalog

def paragraph1 : List String := ["הוא", "דאמר", "כר'", "שמעון", "בן", "ננס"]
def paragraph2 : List String := ["אימר", "דאמר", "רבי", "שמעון", "בן", "ננס", "מפני", "שהוא", "מחרך", "גרם", "כיבוי", "מי", "אמר", "אין", "מדקתני", "סיפא", "רבי", "יוסי", "אוסר", "בכלי", "חרס", "חדשים", "מלאים", "מים", "שאינן", "יכולים", "לקבל", "את", "האור", "והן", "מתבקעין", "ומכבין", "את", "הדליקה", "מכלל", "דתנא", "קמא", "שרי"]
def paragraph3 : List String := ["ת\"ר", "נר", "שעל", "גבי", "טבלא", "מנער", "את", "הטבלא", "והיא", "נופלת", "ואם", "כבתה", "כבתה", "אמרי", "דבי", "רבי", "ינאי", "לא", "שנו", "אלא", "בשוכח", "אבל", "במניח", "נעשה", "בסיס", "לדבר", "האסור"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev causeAllowed (strict burstsAndQuenches : Bool) := !(strict && burstsAndQuenches)
abbrev mayShakeBoard (lampOnBoard placedOnPurpose : Bool) := !(lampOnBoard && placedOnPurpose)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-nannas» then decide ((words.drop 3).take 3 = ["שמעון", "בן", "ננס"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 22).take 3 = ["רבי", "יוסי", "אוסר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 30).take 10 = ["שאינן", "יכולים", "לקבל", "את", "האור", "והן", "מתבקעין", "ומכבין", "את", "הדליקה"]) ∧
    (causeAllowed false b = true ∧ (causeAllowed true b = true ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 61).take 10 = ["לא", "שנו", "אלא", "בשוכח", "אבל", "במניח", "נעשה", "בסיס", "לדבר", "האסור"]) ∧
    (mayShakeBoard true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.IndirectExtinguishing
