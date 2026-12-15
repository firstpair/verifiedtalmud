import VerifiedTalmud.Catalog
/-! 73b:8–9. Even when she says “let him be” so that he not kill her, the rescuers may not kill the attacker on Rabbi Yehuda’s view (the English explains the case). The first flag marks her concern for her degradation, the second her letting him be. When she cares about her degradation but lets him be so that he not kill her: the Rabbis hold the Torah is concerned with her degradation, so he may still be killed; Rabbi Yehuda holds that the Torah permits killing him only where she gave herself over to death. -/
namespace Talmud.LetHimBeLestHeKillMe
open Catalog

def paragraph8 : List String := ["רבי", "יהודה", "אומר", "אף", "האומרת", "הניחו", "לו", "שלא", "יהרגנה:", "במאי", "קמיפלגי"]
def paragraph9 : List String := ["אמר", "רבא", "במקפדת", "על", "פיגמה", "ומניחתו", "שלא", "יהרגנה", "רבנן", "סברי", "אפיגמה", "קפיד", "רחמנא", "והרי", "מקפדת", "על", "פיגמה", "ורבי", "יהודה", "האי", "דקאמר", "רחמנא", "קטליה", "משום", "דמסרה", "נפשה", "לקטלא", "הא", "לא", "מסרה", "נפשה", "לקטלא"]

def words : List String := paragraph8 ++ paragraph9
abbrev rescueKillsRabbis (caresDegradation letsHim : Bool) : Bool := caresDegradation
abbrev rescueKillsYehuda (caresDegradation letsHim : Bool) : Bool := caresDegradation && !letsHim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rava» then decide ((words.drop 11).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 4 = ["אף", "האומרת", "הניחו", "לו"]) ∧
    (rescueKillsYehuda c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 5 = ["רבנן", "סברי", "אפיגמה", "קפיד", "רחמנא"]) ∧
    (rescueKillsRabbis true true = true ∧ rescueKillsYehuda true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LetHimBeLestHeKillMe
