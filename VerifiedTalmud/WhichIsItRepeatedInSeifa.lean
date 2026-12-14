import VerifiedTalmud.Catalog
/-! 67b:1–2. “Wherever” in the latter clause would add nothing, so it must be needed for something; the flags mark the same word in the first clause and a need of its own. Even for Rabbi Yehuda “which is it” in the latter clause is superfluous: it is repeated because the first clause has it; so too “wherever”. -/
namespace Talmud.WhichIsItRepeatedInSeifa
open Catalog

def paragraph1 : List String := ["כל", "מקום", "דסיפא", "לאתויי", "גר", "שנשא", "ממזרת", "אלא", "אי", "אמרת", "רבי", "יוסי", "היא", "כל", "מקום", "דרישא", "כדאמרן", "איזו", "זו", "כדאמרן", "אלא", "כל", "מקום", "דסיפא", "לאתויי", "מאי"]
def paragraph2 : List String := ["ולטעמיך", "לר'", "יהודה", "איזו", "זו", "דסיפ'", "למה", "לי", "אלא", "איידי", "דתנא", "רישא", "איזו", "זו", "תנא", "סיפא", "איזו", "זו", "ה\"נ", "איידי", "דתנא", "רישא", "כל", "מקום", "תנא", "נמי", "סיפא", "כל", "מקום"]

def words : List String := paragraph1 ++ paragraph2
abbrev phraseInSeifa (inRisha needed : Bool) : Bool := inRisha || needed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 2 = ["רבי", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 2 = ["לר'", "יהודה"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 6 = ["אלא", "כל", "מקום", "דסיפא", "לאתויי", "מאי"]) ∧
    (phraseInSeifa false n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 35).take 9 = ["איידי", "דתנא", "רישא", "איזו", "זו", "תנא", "סיפא", "איזו", "זו"]) ∧
    (phraseInSeifa true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.WhichIsItRepeatedInSeifa
