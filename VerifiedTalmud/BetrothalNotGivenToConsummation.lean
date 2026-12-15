import VerifiedTalmud.Catalog
/-! 52a:7–8. A woman can be an agent to accept betrothal for another, even where she becomes her rival. The first flag is that a woman is agent; the second that she becomes a rival. Rav was unsure whether the law follows Abaye or Rava. The first flag is that a woman is agent; the second that she becomes a rival. -/
namespace Talmud.BetrothalNotGivenToConsummation
open Catalog

def paragraph7 : List String := ["ושמע", "מינה", "אשה", "נעשית", "שליח", "לחבירתה", "ואפילו", "במקום", "שנעשית", "לה", "צרה"]
def paragraph8 : List String := ["ואידך", "מאי", "היא", "קידושין", "שאין", "מסורים", "לביאה", "וניחשבה", "משום", "דמספקא", "ליה", "אי", "כאביי", "אי", "כרבא"]

def words : List String := paragraph7 ++ paragraph8
abbrev agentValid (womanAgent rival : Bool) : Bool := womanAgent

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 23).take 1 = ["כאביי"]) else
  if p = «rava» then decide ((words.drop 25).take 1 = ["כרבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 9 = ["אשה", "נעשית", "שליח", "לחבירתה", "ואפילו", "במקום", "שנעשית", "לה", "צרה"]) ∧
    (agentValid true r = true ∧ agentValid false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 6 = ["דמספקא", "ליה", "אי", "כאביי", "אי", "כרבא"]) ∧
    (agentValid true true = true ∧ agentValid w false = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BetrothalNotGivenToConsummation
