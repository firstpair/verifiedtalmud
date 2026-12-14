import VerifiedTalmud.Catalog
/-! 16a:4. Three: the wind, the earthquake and the fire. Rabbi Ḥiyya bar Abba cites Rabbi Yoḥanan on the verses. The model adds one for each. The flags mark the still small voice and its coming after the fire. After the fire, a still small voice, and behold the Lord passed. -/
namespace Talmud.StillSmallVoice
open Catalog

def words : List String := ["ורבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "(מלכים", "א", "יט,", "יא)", "לא", "ברוח", "ה'", "ואחר", "הרוח", "רעש", "לא", "ברעש", "ה'", "ואחר", "הרעש", "אש", "לא", "באש", "ה'", "ואחר", "האש", "קול", "דממה", "דקה", "והנה", "ה'", "עובר"]

abbrev notIn (wind quake fire : Nat) : Nat := wind + quake + fire
abbrev passesBy (stillVoice afterFire : Bool) := stillVoice && afterFire

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 5 = ["ואחר", "הרוח", "רעש", "לא", "ברעש"]) ∧
    (notIn 1 1 1 = 3 ∧ notIn 1 1 n = 2 + n) := by
  refine ⟨by decide, ?_⟩
  unfold notIn
  omega

theorem consequence (a : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 4 = ["קול", "דממה", "דקה", "והנה"]) ∧
    (passesBy true true = true ∧ passesBy false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.StillSmallVoice
