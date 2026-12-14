import VerifiedTalmud.Catalog
/-! 7b:19–20. A true flag marks a caesarean birth, which the verse is read to include. The Rabbis read the verse as requiring an ordinary birth. -/
namespace Talmud.CaesareanBirthOffering
open Catalog

def paragraph19 : List String := ["אלו", "שאין", "מביאות", "כו'", "ר'", "שמעון", "מחייב", "ביוצא", "דופן:", "מ\"ט", "דר\"ש", "אמר", "ר\"ל", "אמר", "קרא", "(ויקרא", "יב,", "ה)", "ואם", "נקבה", "תלד", "לרבות", "לידה", "אחרת", "מאי", "היא", "יוצא", "דופן"]
def paragraph20 : List String := ["ורבנן", "מ\"ט", "א\"ר", "מני", "בר", "פטיש", "(ויקרא", "יב,", "ב)", "אשה", "כי", "תזריע", "וילדה", "עד", "שתלד", "ממקום", "שמזרעת:"]

def words : List String := paragraph19 ++ paragraph20
abbrev shimonObligates (_caesarean : Bool) := true
abbrev rabbisObligate (caesarean : Bool) := !caesarean

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["שמעון", "מחייב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 10 = ["ואם", "נקבה", "תלד", "לרבות", "לידה", "אחרת", "מאי", "היא", "יוצא", "דופן"]) ∧
    (shimonObligates c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 41).take 4 = ["עד", "שתלד", "ממקום", "שמזרעת:"]) ∧
    (shimonObligates c ≠ rabbisObligate c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CaesareanBirthOffering
