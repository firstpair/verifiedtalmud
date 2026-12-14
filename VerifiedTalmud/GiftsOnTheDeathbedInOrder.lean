import VerifiedTalmud.Catalog
/-! 50b:4–5. He gave two hundred, three hundred and four hundred dinars to three people at once, so no one has priority by being first in the document. Mar Kashisha son of Rav Ḥisda cites this to Rav Ashi. The number counts the recipients and the result is the position of the one a creditor collects from first, 0 meaning all share. In sequence, the creditor collects first from the last recipient. -/
namespace Talmud.GiftsOnTheDeathbedInOrder
open Catalog

def paragraph4 : List String := ["א\"ל", "מר", "קשישא", "בריה", "דרב", "חסדא", "לרב", "אשי", "ת\"ש", "שכיב", "מרע", "שאמר", "תנו", "מאתים", "זוז", "לפלוני", "וג'", "מאות", "לפלוני", "וד'", "מאות", "לפלוני", "אין", "אומרים", "כל", "הקודם", "בשטר", "זכה", "לפיכך", "יצא", "עליו", "שט\"ח", "גובה", "מכולן"]
def paragraph5 : List String := ["אבל", "אם", "אמר", "תנו", "מאתים", "זוז", "לפלוני", "ואחריו", "לפלוני", "ואחריו", "לפלוני", "אומרים", "כל", "הקודם", "בשטר", "זכה", "לפיכך", "יצא", "עליו", "שט\"ח", "גובה", "מן", "האחרון", "אין", "לו", "גובה", "משלפניו", "אין", "לו", "גובה", "משלפני", "פניו"]

def words : List String := paragraph4 ++ paragraph5
abbrev giftsTotal (first second third : Nat) : Nat := first + second + third
abbrev firstToPay (inSequence : Bool) (recipients : Nat) : Nat := if inSequence then recipients else 0

def inPassage (p : Person) : Bool :=
  if p = «mar-keshisha-son-of-rav-hisda» then decide ((words.drop 1).take 5 = ["מר", "קשישא", "בריה", "דרב", "חסדא"]) else
  if p = «rav-ashi» then decide ((words.drop 6).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 16 = ["תנו", "מאתים", "זוז", "לפלוני", "וג'", "מאות", "לפלוני", "וד'", "מאות", "לפלוני", "אין", "אומרים", "כל", "הקודם", "בשטר", "זכה"]) ∧
    (giftsTotal 200 300 400 = 900) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 41).take 9 = ["ואחריו", "לפלוני", "ואחריו", "לפלוני", "אומרים", "כל", "הקודם", "בשטר", "זכה"]) ∧
    (firstToPay true 3 = 3 ∧ firstToPay false 3 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftsOnTheDeathbedInOrder
