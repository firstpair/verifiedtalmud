import VerifiedTalmud.Catalog
/-! 13b:3–4. The flags mark that he brings on impure thoughts and that he does so deliberately. Rabbi Ami bars him with both. The flags mark that the act is by hand and that it is a form of adultery. The verse refers to those who commit it with the hand. -/
namespace Talmud.HandsFullOfBlood
open Catalog

def paragraph3 : List String := ["איכא", "דאמרי", "אמר", "רבי", "אמי", "כל", "המביא", "עצמו", "לידי", "הרהור", "אין", "מכניסין", "אותו", "במחיצתו", "של", "הקב\"ה", "כתיב", "הכא", "(בראשית", "לח,", "י)", "וירע", "בעיני", "ה'", "וכתיב", "התם", "(תהלים", "ה,", "ה)", "כי", "לא", "אל", "חפץ", "רשע", "אתה", "לא", "יגורך", "רע"]
def paragraph4 : List String := ["ואמר", "ר'", "אלעזר", "מאי", "דכתיב", "(ישעיהו", "א,", "טו)", "ידיכם", "דמים", "מלאו", "אלו", "המנאפים", "ביד", "תנא", "דבי", "רבי", "ישמעאל", "(שמות", "כ,", "יג)", "לא", "תנאף", "לא", "תהא", "בך", "ניאוף", "בין", "ביד", "בין", "ברגל"]

def words : List String := paragraph3 ++ paragraph4
abbrev barredFromPresence (bringsThoughts deliberate : Bool) : Bool := bringsThoughts && deliberate
abbrev handsFullOfBlood (byHand adultery : Bool) : Bool := byHand && adultery

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 2).take 3 = ["אמר", "רבי", "אמי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 40).take 2 = ["אלעזר", "מאי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 53).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (t d : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 5 = ["כל", "המביא", "עצמו", "לידי", "הרהור"]) ∧
    (barredFromPresence t d = true ↔ t = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

theorem consequence (h a : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 46).take 6 = ["ידיכם", "דמים", "מלאו", "אלו", "המנאפים", "ביד"]) ∧
    (handsFullOfBlood h a = true ↔ h = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

end Talmud.HandsFullOfBlood
