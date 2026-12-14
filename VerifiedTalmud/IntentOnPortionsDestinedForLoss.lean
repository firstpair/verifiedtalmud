import VerifiedTalmud.Catalog
/-! 7a:3–6. The first flag marks portions already lost or burned, the second blood destined to be poured on the base of the altar. Rabbi Zeira compares it to inedible matter that cannot become impure; the question was put to Rabbi Yoḥanan. The questioner is written רב אסי and is not named here, since the catalog has two Rav Asis. Read “those about to be lost or burned”: intent about them is effective, while portions already gone are not. -/
namespace Talmud.IntentOnPortionsDestinedForLoss
open Catalog

def paragraph3 : List String := ["ומי", "אמר", "רב", "אסי", "הכי", "הא", "בעא", "מיניה", "רב", "אסי", "מר'", "יוחנן", "חישב", "לנשפכין", "למחר", "מהו"]
def paragraph4 : List String := ["א\"ל", "רבי", "זירא", "כבר", "שנית", "לנו", "אלל", "אלמא", "האי", "אלל", "כיון", "דלית", "ביה", "מששא", "לא", "קיבל", "טומאה"]
def paragraph5 : List String := ["הני", "נשפכין", "נמי", "כיון", "דלאיבוד", "אזלי", "בהו", "מחשבה", "לא", "מהניא"]
def paragraph6 : List String := ["אלא", "דקתני", "על", "האבוד", "ועל", "השרוף", "קשיא", "אמר", "רבא", "אימא", "על", "העומד", "לאיבוד", "ועל", "העומד", "לישרף"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev effective (alreadyGone pouredBlood : Bool) := !alreadyGone && !pouredBlood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["מר'", "יוחנן"]) else
  if p = «rav-zera» then decide ((words.drop 17).take 2 = ["רבי", "זירא"]) else
  if p = «rava» then decide ((words.drop 50).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 7 = ["כיון", "דלאיבוד", "אזלי", "בהו", "מחשבה", "לא", "מהניא"]) ∧
    (effective g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rava» = true ∧
     (words.drop 52).take 7 = ["אימא", "על", "העומד", "לאיבוד", "ועל", "העומד", "לישרף"]) ∧
    (effective false false = true ∧ effective true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.IntentOnPortionsDestinedForLoss
