import VerifiedTalmud.Catalog
/-! 11a:2–4. The first flag marks a gentile name, the second one that could pass for a Jewish name; names like Hurmiz are unambiguous. The first flag marks unambiguous names; without them the document counts as one made by a common person and is invalid. -/
namespace Talmud.UnambiguousGentileNames
open Catalog

def paragraph2 : List String := ["היכי", "דמי", "שמות", "מובהקין", "אמר", "רב", "פפא", "כגון", "הורמיז", "ואבודינא", "בר", "שיבתאי", "ובר", "קידרי", "ובאטי", "ונקים", "אונא"]
def paragraph3 : List String := ["אבל", "שמות", "שאין", "מובהקים", "מאי", "לא", "אי", "הכי", "אדתני", "סיפא", "לא", "הוזכרו", "אלא", "בזמן", "שנעשו", "בהדיוט", "לפלוג", "וליתני", "בדידה", "בד\"א", "בשמות", "מובהקין", "אבל", "שמות", "שאין", "מובהקין", "לא"]
def paragraph4 : List String := ["הכי", "נמי", "קאמר", "בד\"א", "בשמות", "מובהקין", "אבל", "בשמות", "שאין", "מובהקין", "נעשה", "כמי", "שנעשו", "בהדיוט", "ופסולין"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev unambiguous (gentileName jewishSounding : Bool) : Bool := gentileName && !jewishSounding
abbrev valid (unambiguousNames byCommonPerson : Bool) : Bool := unambiguousNames && !byCommonPerson

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 5).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 5 = ["אמר", "רב", "פפא", "כגון", "הורמיז"]) ∧
    (unambiguous true false = true ∧ unambiguous g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 54).take 5 = ["נעשה", "כמי", "שנעשו", "בהדיוט", "ופסולין"]) ∧
    (valid false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UnambiguousGentileNames
