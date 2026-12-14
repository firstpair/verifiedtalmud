import VerifiedTalmud.Catalog
/-! 8b:4–5. The flags record an errand for a commandment and a place where harm is common. Samuel’s fear of Saul is the proof cited. A true flag denotes the return journey. Rav took responsibility for the way to the study hall and said he did not know about the way back. -/
namespace Talmud.MitzvahEmissaryDanger
open Catalog

def paragraph4 : List String := ["והאמר", "רבי", "אלעזר", "שלוחי", "מצוה", "אינן", "ניזוקין", "היכא", "דשכיח", "היזיקא", "שאני", "שנאמר", "(שמואל", "א", "טז,", "ב)", "ויאמר", "שמואל", "איך", "אלך", "ושמע", "שאול", "והרגני", "ויאמר", "ה'", "עגלת", "בקר", "תקח", "בידך", "וגו'"]
def paragraph5 : List String := ["בעו", "מיניה", "מרב", "הני", "בני", "בי", "רב", "דדיירי", "בבאגא", "מהו", "למיתי", "קדמא", "וחשוכא", "לבי", "רב", "אמר", "להו", "ניתו", "עלי", "ועל", "צוארי", "ניזיל", "מאי", "אמר", "להו", "לא", "ידענא"]

def words : List String := paragraph4 ++ paragraph5
abbrev shielded (mitzvah commonDanger : Bool) := mitzvah && !commonDanger
abbrev answer (returning : Bool) : Option Bool := if returning then none else some true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 17).take 1 = ["שמואל"]) else
  if p = «king-saul» then decide ((words.drop 21).take 1 = ["שאול"]) else
  if p = «rav» then decide ((words.drop 32).take 1 = ["מרב"]) else
  false

theorem textualCase (m c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 8 = ["שלוחי", "מצוה", "אינן", "ניזוקין", "היכא", "דשכיח", "היזיקא", "שאני"]) ∧
    (shielded m c = true ↔ m = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «rav» = true ∧
     (words.drop 47).take 10 = ["ניתו", "עלי", "ועל", "צוארי", "ניזיל", "מאי", "אמר", "להו", "לא", "ידענא"]) ∧
    (answer r = none ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MitzvahEmissaryDanger
