import VerifiedTalmud.Catalog
/-! 26b:8–9. The number counts residents, the flag whether he must renounce to each separately. One renunciation suffices instead of four. Rav Kahana, who taught the other version, is not identified here. The first flag selects Rabbi Eliezer, who assumes the house is renounced with the courtyard; the second that the man says he renounces it. The question arises exactly when his words contradict the default of each view. -/
namespace Talmud.RenouncingToFiveResidents
open Catalog

def paragraph8 : List String := ["רב", "כהנא", "מתני", "הכי", "רב", "טביומי", "מתני", "הכי", "כמאן", "אזלא", "הא", "דתניא", "ה'", "ששרוים", "בחצר", "אחד", "ושכח", "אחד", "מהן", "ולא", "עירב", "כשהוא", "מבטל", "רשותו", "אינו", "צריך", "לבטל", "רשות", "לכל", "אחד", "ואחד", "כמאן", "אמר", "רב", "הונא", "בר", "יהודה", "אמר", "רב", "ששת", "כמאן", "כר\"א"]
def paragraph9 : List String := ["א\"ל", "רב", "פפא", "לאביי", "לר\"א", "אי", "אמר", "לא", "מבטילנא", "ולרבנן", "אי", "אמר", "מבטילנא", "מאי"]

def words : List String := paragraph8 ++ paragraph9
abbrev renunciations (residents : Nat) (eachSeparately : Bool) : Nat := if eachSeparately then residents - 1 else 1
abbrev asked (eliezerView statesRenounce : Bool) : Bool := eliezerView != statesRenounce

def inPassage (p : Person) : Bool :=
  if p = «rebbi-tavyome» then decide ((words.drop 4).take 2 = ["רב", "טביומי"]) else
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 32).take 5 = ["אמר", "רב", "הונא", "בר", "יהודה"]) else
  if p = «rav-sheshet» then decide ((words.drop 37).take 4 = ["אמר", "רב", "ששת", "כמאן"]) else
  if p = «rav-pappa» then decide ((words.drop 43).take 3 = ["רב", "פפא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 44).take 2 = ["פפא", "לאביי"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-tavyome» = true ∧
     inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 7 = ["אינו", "צריך", "לבטל", "רשות", "לכל", "אחד", "ואחד"]) ∧
    (renunciations 5 false = 1 ∧ renunciations 5 true = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rebbi-tavyome» = true ∧
     inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 47).take 4 = ["אי", "אמר", "לא", "מבטילנא"]) ∧
    (asked true false = true ∧ asked false true = true ∧ asked e e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RenouncingToFiveResidents
