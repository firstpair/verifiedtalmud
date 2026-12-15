import VerifiedTalmud.Catalog
/-! 86a:19–20. The flags mark Rabbi Meir’s view and the agent’s declaration. Without the declaration Rabbi Meir has the second husband divorce her and the child is a mamzer. With the same flags: for the Rabbis the child is not a mamzer; the agent takes the bill back and gives it again before two, making the declaration. -/
namespace Talmud.AgentWhoDidNotSayWrittenBeforeMe
open Catalog

def paragraph19 : List String := ["מנינא", "דסיפא", "למעוטי", "הא", "דתניא", "המביא", "גט", "ממדינת", "הים", "נתנו", "לה", "ולא", "אמר", "(לה)", "בפני", "נכתב", "ובפני", "נחתם", "יוציא", "והולד", "ממזר", "דברי", "רבי", "מאיר"]
def paragraph20 : List String := ["וחכ\"א", "אין", "הולד", "ממזר", "כיצד", "יעשה", "יטלנו", "הימנה", "ויחזור", "ויתננו", "לה", "בפני", "שנים", "ויאמר", "בפני", "נכתב", "ובפני", "נחתם:"]

def words : List String := paragraph19 ++ paragraph20
abbrev mamzer (meirView saidDeclaration : Bool) := meirView && !saidDeclaration

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 22).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 6 = ["יוציא", "והולד", "ממזר", "דברי", "רבי", "מאיר"]) ∧
    (mamzer true false = true ∧ mamzer m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 4 = ["וחכ\"א", "אין", "הולד", "ממזר"]) ∧
    (mamzer false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AgentWhoDidNotSayWrittenBeforeMe
