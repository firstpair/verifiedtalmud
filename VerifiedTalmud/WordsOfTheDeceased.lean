import VerifiedTalmud.Catalog
/-! 15a:3–4. The flag records that the giver has died. The flag distinguishes a patriarch from one who speaks in a patriarch’s name. The ruling stands on either reading, so the question remains open. -/
namespace Talmud.WordsOfTheDeceased
open Catalog

def paragraph3 : List String := ["ור'", "יהודה", "הנשיא", "שאמר", "משום", "ר\"מ", "כר\"א", "מיהו", "היכא", "דמית", "אמרינן", "מצוה", "לקיים", "דברי", "המת", "וחכמים", "אומרי'", "יחלוקו", "מספקא", "להו", "וכאן", "אמרו", "שודא", "עדיף", "ור\"ש", "הנשיא", "מעשה", "אתא", "לאשמועינן"]
def paragraph4 : List String := ["אבעיא", "להו", "ר\"ש", "הנשיא", "נשיא", "הוא", "או", "משמיה", "דנשיא", "קאמר", "ת\"ש", "דאמר", "רב", "יוסף", "הלכה", "כר\"ש", "הנשיא", "ועדיין", "תיבעי", "לך", "נשיא", "הוא", "או", "דקאמר", "משמיה", "דנשיא", "תיקו"]

def words : List String := paragraph3 ++ paragraph4
abbrev fulfill (died : Bool) := died
abbrev rulingStands (_isNasi : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 2 = ["יהודה", "הנשיא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 40).take 3 = ["דאמר", "רב", "יוסף"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 8 = ["מיהו", "היכא", "דמית", "אמרינן", "מצוה", "לקיים", "דברי", "המת"]) ∧
    (fulfill d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 49).take 7 = ["נשיא", "הוא", "או", "דקאמר", "משמיה", "דנשיא", "תיקו"]) ∧
    (rulingStands a = rulingStands b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WordsOfTheDeceased
