import VerifiedTalmud.Catalog
/-! 25a:9–10. The first flag marks one who presses early, in the common season; a late presser is not trusted. They are like Judea: trusted on wine in its season and on oil in its season, never across seasons. The flags mark wine and the wine season. -/
namespace Talmud.OilOfEarlyAndLatePressers
open Catalog

def paragraph9 : List String := ["אמר", "רב", "נחמן", "לא", "קשיא", "הא", "בחרפי", "הא", "באפלי", "א\"ל", "רב", "אדא", "בר", "אהבה", "כגון", "מאי", "כאותן", "של", "בית", "אביך"]
def paragraph10 : List String := ["רב", "יוסף", "אמר", "בגלילא", "שנו", "איתיביה", "אביי", "עבר", "הירדן", "וגליל", "הרי", "הן", "כיהודה", "נאמנין", "על", "היין", "בשעת", "היין", "ועל", "השמן", "בשעת", "השמן", "אבל", "לא", "על", "היין", "בשעת", "השמן", "ולא", "על", "השמן", "בשעת", "היין"]

def words : List String := paragraph9 ++ paragraph10
abbrev trustedNachman (earlyPresser inSeason : Bool) := earlyPresser && inSeason
abbrev trustedFor (isWine wineSeason : Bool) := isWine == wineSeason

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 20).take 3 = ["רב", "יוסף", "אמר"]) else
  if p = «abaye» then decide ((words.drop 25).take 2 = ["איתיביה", "אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 4 = ["הא", "בחרפי", "הא", "באפלי"]) ∧
    (trustedNachman false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 33).take 9 = ["נאמנין", "על", "היין", "בשעת", "היין", "ועל", "השמן", "בשעת", "השמן"]) ∧
    (trustedFor w w = true ∧ trustedFor w (!w) = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OilOfEarlyAndLatePressers
