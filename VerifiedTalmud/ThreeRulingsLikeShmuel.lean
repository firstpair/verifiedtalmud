import VerifiedTalmud.Catalog
/-! 41b:6–9. Count the three topics once each. Abaye says his master followed Rav in everything except these three. Let r be the practices that follow Rav. -/
namespace Talmud.ThreeRulingsLikeShmuel
open Catalog

def paragraph6 : List String := ["איתמר", "רב", "אמר", "אין", "מתירין", "מבגד", "לבגד", "ושמואל", "אמר", "מתירין", "מבגד", "לבגד"]
def paragraph7 : List String := ["רב", "אמר", "אין", "מדליקין", "מנר", "לנר", "ושמואל", "אמר", "מדליקין", "מנר", "לנר"]
def paragraph8 : List String := ["רב", "אמר", "אין", "הלכה", "כרבי", "שמעון", "בגרירה", "ושמואל", "אמר", "הלכה", "כר'", "שמעון", "בגרירה"]
def paragraph9 : List String := ["אמר", "אביי", "כל", "מילי", "דמר", "עביד", "כרב", "לבר", "מהני", "תלת", "דעביד", "כשמואל", "מתירין", "מבגד", "לבגד", "ומדליקין", "מנר", "לנר", "והלכה", "כרבי", "שמעון", "בגרירה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 4 = ["רב", "אמר", "אין", "מתירין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["ושמואל"]) else
  if p = «abaye» then decide ((words.drop 37).take 1 = ["אביי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 27).take 3 = ["כרבי", "שמעון", "בגרירה"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 3 = ["מתירין", "מבגד", "לבגד"] ∧
     (words.drop 15).take 3 = ["מדליקין", "מנר", "לנר"] ∧
     (words.drop 29).take 1 = ["בגרירה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (total r : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 43).take 5 = ["לבר", "מהני", "תלת", "דעביד", "כשמואל"]) ∧
    (total = r + 3 → total - r = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeRulingsLikeShmuel
