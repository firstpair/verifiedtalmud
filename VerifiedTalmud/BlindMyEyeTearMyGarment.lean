import VerifiedTalmud.Catalog
/-! 92a:4–6. The flags mark that he paid and that he asked forgiveness. Payment alone does not bring forgiveness; Abraham prayed for Abimelech once asked. Abimelech king of Gerar has no catalog entry (only Abimelech son of Gideon) and is unnamed. The flags mark bodily injury and an explicit condition of exemption. For bodily injury he is liable even on that condition; for property the condition exempts. -/
namespace Talmud.BlindMyEyeTearMyGarment
open Catalog

def paragraph4 : List String := ["מתני׳", "אע\"פ", "שהוא", "נותן", "לו", "אין", "נמחל", "לו", "עד", "שיבקש", "ממנו", "שנאמר", "(בראשית", "כ,", "ז)", "ועתה", "השב", "אשת", "וגו'", "ומנין", "שאם", "לא", "מחל", "לו", "שהוא", "אכזרי", "שנאמר", "(בראשית", "כ,", "יז)", "ויתפלל", "אברהם", "אל", "האלהים", "וירפא", "אלהים", "את", "אבימלך", "וגו'"]
def paragraph5 : List String := ["האומר", "סמא", "את", "עיני", "קטע", "את", "ידי", "שבר", "את", "רגלי", "חייב", "ע\"מ", "לפטור", "חייב"]
def paragraph6 : List String := ["קרע", "את", "כסותי", "שבר", "את", "כדי", "חייב", "ע\"מ", "לפטור", "פטור", "עשה", "כן", "לאיש", "פלוני", "על", "מנת", "לפטור", "חייב", "בין", "בגופו", "בין", "בממונו:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev forgiven (paid asked : Bool) : Bool := paid && asked
abbrev liable (bodily conditionExempt : Bool) : Bool := bodily || !conditionExempt

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 30).take 3 = ["ויתפלל", "אברהם", "אל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abraham» = true ∧
     (words.drop 5).take 6 = ["אין", "נמחל", "לו", "עד", "שיבקש", "ממנו"]) ∧
    (forgiven true true = true ∧ forgiven p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c : Bool) :
    (inPassage «abraham» = true ∧
     (words.drop 53).take 10 = ["קרע", "את", "כסותי", "שבר", "את", "כדי", "חייב", "ע\"מ", "לפטור", "פטור"]) ∧
    (liable true c = true ∧ liable false true = false ∧ liable false false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BlindMyEyeTearMyGarment
