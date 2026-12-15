import VerifiedTalmud.Catalog
/-! 23a:3–4. The theorem records the ages of the next paragraph only; this quote gives the context: what a blemish disqualifies, bestiality and idolatry also disqualify. Ages are in months, following the English: a lamb up to twelve months, a ram from just past thirteen. A palges of thirteen months is neither, hence the dilemma. -/
namespace Talmud.PalgesForARamOrALamb
open Catalog

def paragraph3 : List String := ["עבודת", "כוכבים", "דכתיב", "(דברים", "ד,", "טז)", "פן", "תשחיתון", "ועשיתם", "לכם", "פסל", "כל", "שהמום", "פוסל", "בו", "דבר", "ערוה", "ועבודת", "כוכבים", "פוסלין", "בו", "וכל", "שאין", "המום", "פוסל", "בו", "אין", "דבר", "ערוה", "ועבודת", "כוכבים", "פוסלין", "בו", "והני", "עופות", "הואיל", "ולא", "פסיל", "בהו", "מומא", "דאמר", "מר", "תמות", "וזכרות", "בבהמה", "ואין", "תמות", "וזכרות", "בעופות", "אימא", "דבר", "ערוה", "ועבודת", "כוכבים", "נמי", "לא", "לפסול", "בהו", "קא", "משמע", "לן"]
def paragraph4 : List String := ["בעי", "רבי", "זירא", "האומר", "הרי", "עלי", "עולת", "בהמה", "מן", "האיל", "או", "מן", "הכבש", "והביא", "פלגס", "מהו"]

def words : List String := paragraph3 ++ paragraph4
abbrev isLamb (months : Nat) : Bool := decide (months ≤ 12)
abbrev isRam (months : Nat) : Bool := decide (13 < months)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 62).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 11).take 10 = ["כל", "שהמום", "פוסל", "בו", "דבר", "ערוה", "ועבודת", "כוכבים", "פוסלין", "בו"]) ∧
    (isLamb 12 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 74).take 3 = ["והביא", "פלגס", "מהו"]) ∧
    (isLamb 13 = false ∧ isRam 13 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PalgesForARamOrALamb
