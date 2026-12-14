import VerifiedTalmud.Catalog
/-! 23b:7–8. Her own admission forbids her, whatever the witnesses say. Witnesses to the captivity keep her forbidden; without them and without her admission she would not be. -/
namespace Talmud.CaptiveAndHerCounterpart
open Catalog

def paragraph7 : List String := ["רב", "פפא", "אמר", "כולה", "דאיכא", "עדים", "ואיכא", "עד", "אחד", "דקא", "אפיך", "אמרה", "אני", "טמאה", "וחברתי", "טהורה", "ואמר", "לה", "עד", "אחד", "את", "טהורה", "וחברתך", "טמאה", "איהי", "שויתא", "לנפשה", "חתיכה", "דאיסורא", "חברתה", "משתריא", "אפומא", "דידה"]
def paragraph8 : List String := ["אני", "טהורה", "וחברתי", "טמאה", "ואמר", "לה", "עד", "אחד", "את", "טמאה", "וחברתך", "טהורה", "איהי", "כיון", "דאיכא", "עדים", "לאו", "כל", "כמינה", "חברתה", "משתריא", "אפומא", "דעד"]

def words : List String := paragraph7 ++ paragraph8
abbrev selfForbidden (saysTainted witnessesOfCaptivity : Bool) := saysTainted || witnessesOfCaptivity

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["רב", "פפא", "אמר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 24).take 5 = ["איהי", "שויתא", "לנפשה", "חתיכה", "דאיסורא"]) ∧
    (selfForbidden true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 45).take 7 = ["איהי", "כיון", "דאיכא", "עדים", "לאו", "כל", "כמינה"]) ∧
    (selfForbidden s true = true ∧ selfForbidden false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CaptiveAndHerCounterpart
