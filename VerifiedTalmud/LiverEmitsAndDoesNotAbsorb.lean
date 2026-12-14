import VerifiedTalmud.Catalog
/-! 110b:4–6. Rav Safra brought Abaye’s question west and received this report. The pair gives whether it forbids other food and whether it becomes forbidden. The Mishnah’s reason is that liver emits and does not absorb. -/
namespace Talmud.LiverEmitsAndDoesNotAbsorb
open Catalog

def paragraph4 : List String := ["אמר", "ליה", "אביי", "לרב", "ספרא", "כי", "סלקת", "להתם", "בעי", "מינייהו", "כבדא", "מה", "אתון", "ביה", "כי", "סליק", "אשכחיה", "לרב", "זריקא", "אמר", "ליה", "אנא", "שלקי", "ליה", "לרבי", "אמי", "ואכל"]
def paragraph5 : List String := ["כי", "אתא", "לגביה", "אמר", "ליה", "למיסר", "נפשה", "לא", "קא", "מיבעיא", "לי", "כי", "קמבעיא", "לי", "למיסר", "חבירתה"]
def paragraph6 : List String := ["מ\"ש", "למיסר", "נפשה", "דלא", "מיבעיא", "לך", "דתנן", "אינה", "נאסרת", "למיסר", "חבירתה", "נמי", "לא", "תבעי", "לך", "דתנן", "הכבד", "אוסרת", "ואינה", "נאסרת", "מפני", "שהיא", "פולטת", "ואינה", "בולעת", "אמר", "ליה", "דילמא", "התם", "בכבדא", "דאיסורא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev ateOf (cook : Person) : Option Person := if cook = «rabbi-zerika» then some «rabbi-ammi» else none
abbrev verdict (emits absorbs : Bool) : Bool × Bool := (emits, absorbs)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rav-safra» then decide ((words.drop 4).take 1 = ["ספרא"]) else
  if p = «rabbi-zerika» then decide ((words.drop 18).take 1 = ["זריקא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 25).take 1 = ["אמי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 21).take 6 = ["אנא", "שלקי", "ליה", "לרבי", "אמי", "ואכל"]) ∧
    (ateOf «rabbi-zerika» = some «rabbi-ammi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 64).take 4 = ["שהיא", "פולטת", "ואינה", "בולעת"]) ∧
    (verdict e a = (true, false) ↔ e = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

end Talmud.LiverEmitsAndDoesNotAbsorb
