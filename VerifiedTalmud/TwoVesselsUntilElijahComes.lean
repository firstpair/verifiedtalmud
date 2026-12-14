import VerifiedTalmud.Catalog
/-! 37a:7–9. One claimant gets the small vessel and the other its value out of the large one, so nine hundred remain. Rabbi Yose has everything laid aside so that the swindler loses. Each receives one hundred. The Gemara sets this against the inference that money is taken out of possession in a case of doubt. -/
namespace Talmud.TwoVesselsUntilElijahComes
open Catalog

def paragraph7 : List String := ["וכן", "שני", "כלים", "אחד", "יפה", "מנה", "ואחד", "יפה", "אלף", "זוז", "זה", "אומר", "יפה", "שלי", "וזה", "אומר", "יפה", "שלי", "נותן", "את", "הקטן", "לאחד", "מהן", "ומתוך", "הגדול", "נותן", "דמי", "קטן", "לשני", "והשאר", "יהא", "מונח", "עד", "שיבא", "אליהו", "א\"ר", "יוסי", "א\"כ", "מה", "הפסיד", "הרמאי", "אלא", "הכל", "יהא", "מונח", "עד", "שיבא", "אליהו:"]
def paragraph8 : List String := ["גמ׳", "אלמא", "מספיקא", "מפקינן", "ממונא", "ולא", "אמרינן", "אוקי", "ממונא", "בחזקת", "מריה"]
def paragraph9 : List String := ["ורמינהי", "שנים", "שהפקידו", "אצל", "אחד", "זה", "מנה", "וזה", "מאתים", "זה", "אומר", "שלי", "מאתים", "וזה", "אומר", "שלי", "מאתים", "נותן", "לזה", "מנה", "ולזה", "מנה", "והשאר", "יהא", "מונח", "עד", "שיבא", "אליהו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev laidAside (small large : Nat) : Nat := large - small
abbrev yoseLaidAside (small large : Nat) : Nat := small + large
abbrev remainder (first second : Nat) : Nat := first + second - 2 * min first second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 36).take 1 = ["יוסי"]) else
  if p = «elijah» then decide ((words.drop 46).take 2 = ["שיבא", "אליהו:"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 3).take 7 = ["אחד", "יפה", "מנה", "ואחד", "יפה", "אלף", "זוז"] ∧
     (words.drop 23).take 12 = ["ומתוך", "הגדול", "נותן", "דמי", "קטן", "לשני", "והשאר", "יהא", "מונח", "עד", "שיבא", "אליהו"]) ∧
    (laidAside 100 1000 = 900 ∧ yoseLaidAside 100 1000 = 1100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 64).take 4 = ["זה", "מנה", "וזה", "מאתים"] ∧
     (words.drop 76).take 11 = ["נותן", "לזה", "מנה", "ולזה", "מנה", "והשאר", "יהא", "מונח", "עד", "שיבא", "אליהו"]) ∧
    (remainder 100 200 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoVesselsUntilElijahComes
