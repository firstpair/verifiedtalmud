import VerifiedTalmud.Catalog
/-! 30a:3. Read the question under the broader interpretation of Rabbi Yeshevav, beyond merely disputing Rabbi Simai. When remaining married is barred, the two tests part company exactly if betrothal can take effect. In the proposed taxonomy restrict the betrothal bar to prohibitions and general positive obligations. The requirement in this example is positive and office-specific. This models only the reply in this discussion. -/
namespace Talmud.APositiveRuleSpecificToTheHighPriest
open Catalog

def words : List String := ["איכא", "בינייהו", "בעולה", "לכ\"ג", "ומ\"ש", "דהוה", "ליה", "עשה", "שאינו", "שוה", "בכל"]

def context30ap2 : List String := ["הניחא", "לר'", "ישבב", "אי", "לאפוקי", "מטעמא", "דר'", "סימאי", "קאתי", "שפיר", "אלא", "אי", "טעמא", "דנפשיה", "קאמר", "כל", "שאין", "לו", "ביאה", "בישראל", "הולד", "ממזר", "ואפי'", "חייבי", "עשה", "מאי", "בינייהו"]
def context29bp7 : List String := ["ולאפוקי", "מהאי", "תנא", "דתניא", "ולו", "תהיה", "לאשה", "שמעון", "התימני", "אומר", "אשה", "שיש", "בה", "הויה", "רבי", "שמעון", "בן", "מנסיא", "אומר", "אשה", "הראויה", "לקיימה"]
def difference (betrothal mayRemain : Bool) := betrothal != mayRemain
def bars (positive general : Bool) := !positive || general
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yeshevav» then decide ((context30ap2.drop 1).take 2 = ["לר'", "ישבב"]) else
  if p = «rebbi-simai» then decide ((context30ap2.drop 6).take 2 = ["דר'", "סימאי"]) else
  false

theorem textualCase (takesEffect : Bool) :
    (inPassage «rabbi-yeshevav» = true ∧
     inPassage «rebbi-simai» = true ∧
     (words.drop 0).take 4 = ["איכא", "בינייהו", "בעולה", "לכ\"ג"]) ∧
    (((context29bp7.drop 10).take 4 = ["אשה", "שיש", "בה", "הויה"] ∧ (context29bp7.drop 19).take 3 = ["אשה", "הראויה", "לקיימה"]) ∧ (difference takesEffect false = true ↔ takesEffect = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases takesEffect <;> decide

theorem consequence (pos general : Bool) :
    (inPassage «rabbi-yeshevav» = true ∧
     inPassage «rebbi-simai» = true ∧
     (words.drop 4).take 7 = ["ומ\"ש", "דהוה", "ליה", "עשה", "שאינו", "שוה", "בכל"]) ∧
    (((context29bp7.drop 10).take 4 = ["אשה", "שיש", "בה", "הויה"] ∧ (context29bp7.drop 19).take 3 = ["אשה", "הראויה", "לקיימה"]) ∧ ((difference (!bars pos general) false = true) ↔ pos = true ∧ general = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases pos <;> cases general <;> decide

end Talmud.APositiveRuleSpecificToTheHighPriest
