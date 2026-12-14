import VerifiedTalmud.Catalog
/-! 6b:25–26. The flags mark following Rabbi Meir and reaching an olive-bulk. For Rabbi Meir, placing is like smearing, and any amount suffices. Rabbi Yehuda derives placing on a stranger from placing elsewhere, which is an olive-bulk. Smearing oil to anoint kings and priests counts in any amount according to all. -/
namespace Talmud.AnyAmountOrOliveOfAnointingOil
open Catalog

def paragraph25 : List String := ["ר\"מ", "ור'", "יהודה", "במאי", "פליגי", "א\"ר", "יוסף", "בהא", "פליגי", "ר\"מ", "סבר", "על", "בשר", "אדם", "לא", "ייסך", "כתיב", "וכתיב", "(שמות", "ל,", "לג)", "ואשר", "יתן", "ממנו", "על", "זר", "מה", "סיכה", "כל", "שהוא", "אף", "נתינה", "כל", "שהוא"]
def paragraph26 : List String := ["ורבי", "יהודה", "סבר", "ילפינן", "נתינה", "דעל", "זר", "מנתינה", "דעלמא", "מה", "נתינה", "דעלמא", "כזית", "אף", "נתינה", "דעל", "זר", "כזית", "אבל", "סיכה", "למימשח", "מלכים", "וכהנים", "דברי", "הכל", "כל", "שהוא"]

def words : List String := paragraph25 ++ paragraph26
abbrev liableForPlacing (followsMeir reachesOlive : Bool) := followsMeir || reachesOlive

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 3 = ["יוסף", "בהא", "פליגי"]) else
  if p = «rabbi-meir» then decide ((words.drop 9).take 3 = ["ר\"מ", "סבר", "על"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 34).take 3 = ["ורבי", "יהודה", "סבר"]) else
  false

theorem textualCase (m o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 8 = ["מה", "סיכה", "כל", "שהוא", "אף", "נתינה", "כל", "שהוא"]) ∧
    (liableForPlacing true o = true ∧ (liableForPlacing m o = false ↔ m = false ∧ o = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 43).take 9 = ["מה", "נתינה", "דעלמא", "כזית", "אף", "נתינה", "דעל", "זר", "כזית"] ∧
     (words.drop 52).take 9 = ["אבל", "סיכה", "למימשח", "מלכים", "וכהנים", "דברי", "הכל", "כל", "שהוא"]) ∧
    (liableForPlacing false o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AnyAmountOrOliveOfAnointingOil
