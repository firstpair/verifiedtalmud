import VerifiedTalmud.Catalog
/-! 93b:4–6. Each of the three mentions excludes one: his slave, his agent and his wife. All three are distinct cases. The flags mark that the person is commanded in mitzvot and that the person is like the owner’s own body. One might think whoever is commanded (the agent) or like his body (the wife) leans; so each needs its own exclusion. -/
namespace Talmud.ThreeHandsExcludedFromLeaning
open Catalog

def paragraph4 : List String := ["והעבד", "והשליח", "והאשה:", "תנו", "רבנן", "(ויקרא", "א,", "ד)", "ידו", "ולא", "יד", "עבדו", "ידו", "ולא", "יד", "שלוחו", "ידו", "ולא", "יד", "אשתו"]
def paragraph5 : List String := ["כל", "הני", "למה", "לי", "צריכא", "אי", "כתב", "רחמנא", "חד", "הוה", "אמינא", "למעוטי", "עבד", "דלאו", "בר", "מצות", "אבל", "שליח", "דבר", "מצוה", "הוא", "ושלוחו", "של", "אדם", "כמותו", "אימא", "לסמוך"]
def paragraph6 : List String := ["ואי", "אשמעינן", "הני", "תרתי", "דלאו", "כגופיה", "דמיא", "אבל", "אשתו", "דכגופיה", "דמיא", "אימא", "תיסמך", "צריכא:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev exclusionsNeeded (slave agent wife : Bool) : Nat := (if slave then 1 else 0) + (if agent then 1 else 0) + (if wife then 1 else 0)
abbrev wouldLean (commanded likeHisBody : Bool) : Bool := commanded || likeHisBody

theorem textualCase  :
    ((words.drop 8).take 12 = ["ידו", "ולא", "יד", "עבדו", "ידו", "ולא", "יד", "שלוחו", "ידו", "ולא", "יד", "אשתו"]) ∧
    (exclusionsNeeded true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c b : Bool) :
    ((words.drop 54).take 6 = ["אבל", "אשתו", "דכגופיה", "דמיא", "אימא", "תיסמך"]) ∧
    (wouldLean c b = false ↔ c = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

end Talmud.ThreeHandsExcludedFromLeaning
