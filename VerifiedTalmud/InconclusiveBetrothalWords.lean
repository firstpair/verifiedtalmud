import VerifiedTalmud.Catalog
/-! 5b:14–16. Three formulas certainly betroth and three leave no room for concern. The first flag marks a conclusive formula. The second is the view Rav Pappa attributes to Shmuel, that inconclusive intimations count. -/
namespace Talmud.InconclusiveBetrothalWords
open Catalog

def paragraph14 : List String := ["אמר", "שמואל", "בקידושין", "נתן", "לה", "כסף", "ושוה", "כסף", "ואמר", "לה", "הרי", "את", "מקודשת", "הרי", "את", "מאורסת", "הרי", "את", "(לי)", "לאינתו", "הרי", "זו", "מקודשת", "הריני", "אישך", "הריני", "בעליך", "הריני", "ארוסיך", "אין", "כאן", "בית", "מיחוש"]
def paragraph15 : List String := ["וכן", "בגירושין", "נתן", "לה", "ואמר", "לה", "הרי", "את", "משולחת", "הרי", "את", "מגורשת", "הרי", "את", "מותרת", "לכל", "אדם", "הרי", "זו", "מגורשת", "איני", "אישך", "איני", "בעליך", "איני", "ארוסיך", "אין", "כאן", "בית", "מיחוש"]
def paragraph16 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "למימרא", "דסבר", "שמואל", "ידים", "שאין", "מוכיחות", "הויין", "ידים"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev takesEffect (clear inconclusiveCounts : Bool) := clear || inconclusiveCounts

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["אמר", "שמואל", "בקידושין"]) else
  if p = «rav-pappa» then decide ((words.drop 65).take 3 = ["רב", "פפא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 67).take 1 = ["לאביי"]) else
  false

theorem textualCase (v n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 6 = ["הרי", "את", "מקודשת", "הרי", "את", "מאורסת"] ∧
     (words.drop 23).take 6 = ["הריני", "אישך", "הריני", "בעליך", "הריני", "ארוסיך"]) ∧
    (v = 3 → n = 3 → v + n = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 71).take 5 = ["ידים", "שאין", "מוכיחות", "הויין", "ידים"]) ∧
    (takesEffect false h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.InconclusiveBetrothalWords
