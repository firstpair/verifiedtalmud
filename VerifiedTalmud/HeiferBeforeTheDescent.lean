import VerifiedTalmud.Catalog
/-! 82a:2–3. The first flag records that the killer was found before the heifer’s neck was broken; the second that it had already gone down to the valley. Once the heifer has gone down to the rough valley it is forbidden even if the killer is then found. -/
namespace Talmud.HeiferBeforeTheDescent
open Catalog

def paragraph2 : List String := ["ועגלה", "ערופה", "לאו", "שחיטה", "ראויה", "היא", "והתנן", "נמצא", "ההורג", "עד", "שלא", "תערף", "העגלה", "תצא", "ותרעה", "בעדר", "אמר", "ר\"ש", "בן", "לקיש", "משום", "רבי", "ינאי", "עגלה", "ערופה", "אינה", "משנה"]
def paragraph3 : List String := ["ומי", "אמר", "רבי", "ינאי", "הכי", "והאמר", "רבי", "ינאי", "גבול", "שמעתי", "בה", "ושכחתי", "ונסבין", "חבריא", "לומר", "ירידתה", "לנחל", "איתן", "אוסרתה"]

def words : List String := paragraph2 ++ paragraph3
abbrev grazes (killerFound descended : Bool) := killerFound && !descended

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 21).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 13).take 3 = ["תצא", "ותרעה", "בעדר"]) ∧
    (grazes f false = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 42).take 4 = ["ירידתה", "לנחל", "איתן", "אוסרתה"]) ∧
    (grazes true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HeiferBeforeTheDescent
