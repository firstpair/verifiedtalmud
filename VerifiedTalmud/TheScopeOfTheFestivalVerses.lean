import VerifiedTalmud.Catalog
/-! 32b:1–4. Rav Naḥman’s wish for redemption does not change the exclusion in the first example. Compare punishment of Israel and of the other nations as presented here, for all three themes. Isolate this further restriction. The contrast holds the absence of punitive content fixed. -/
namespace Talmud.TheScopeOfTheFestivalVerses
open Catalog

def paragraph1 : List String := ["גמ׳", "מלכיות", "כגון", "(יחזקאל", "כ,", "לא)", "חי", "אני", "נאם", "ה'", "[אלהים]", "אם", "לא", "ביד", "חזקה", "ובזרוע", "נטויה", "ובחמה", "שפוכה", "אמלוך", "עליכם", "ואע\"ג", "דא\"ר", "נחמן", "כל", "כי", "האי", "ריתחא", "לירתח", "קודשא", "בריך", "הוא", "עלן", "וליפרוקינן", "כיון", "דבריתחא", "אמור", "אדכורי", "ריתחא", "בריש", "שתא", "לא", "מדכרינן"]
def paragraph2 : List String := ["זכרון", "כגון", "(תהלים", "עח,", "לט)", "ויזכור", "כי", "בשר", "המה", "וגו'", "שופר", "כגון", "(הושע", "ה,", "ח)", "תקעו", "שופר", "בגבעה", "וגו'"]
def paragraph3 : List String := ["אבל", "אם", "בא", "לומר", "מלכות", "זכרון", "ושופר", "של", "פורענות", "של", "עובדי", "כוכבים", "אומר", "מלכות", "כגון", "(תהלים", "צט,", "א)", "ה'", "מלך", "ירגזו", "עמים", "וכגון", "(תהלים", "י,", "טז)", "ה'", "מלך", "עולם", "ועד", "אבדו", "גוים", "מארצו", "זכרון", "כגון", "(תהלים", "קלז,", "ז)", "זכור", "ה'", "לבני", "אדום", "וגו'", "שופר", "כגון", "(זכריה", "ט,", "יד)", "וה'", "אלהים", "בשופר", "יתקע", "והלך", "בסערות", "תימן", "וכתיב", "(זכריה", "ט,", "טו)", "ה'", "צבאות", "יגן", "עליהם"]
def paragraph4 : List String := ["אין", "מזכירין", "זכרון", "של", "יחיד", "ואפילו", "לטובה", "כגון", "(תהלים", "קו,", "ד)", "זכרני", "ה'", "ברצון", "עמך", "וכגון", "(נחמיה", "ה,", "יט)", "זכרה", "לי", "אלהי", "לטובה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
inductive Theme1268 where
  | kingship | memory | shofar
  deriving DecidableEq
open Theme1268
abbrev usable1268 (theme : Theme1268) (punishmentOfIsrael individual : Bool) := punishmentOfIsrael = false ∧ (theme ≠ memory ∨ individual = false)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 23).take 1 = ["נחמן"]) else
  false

theorem textualCase (t : Theme1268) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 34).take 9 = ["כיון", "דבריתחא", "אמור", "אדכורי", "ריתחא", "בריש", "שתא", "לא", "מדכרינן"] ∧
     (words.drop 62).take 13 = ["אבל", "אם", "בא", "לומר", "מלכות", "זכרון", "ושופר", "של", "פורענות", "של", "עובדי", "כוכבים", "אומר"]) ∧
    (¬ usable1268 t true false ∧ usable1268 t false false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 125).take 7 = ["אין", "מזכירין", "זכרון", "של", "יחיד", "ואפילו", "לטובה"]) ∧
    (¬ usable1268 memory false true ∧ usable1268 memory false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheScopeOfTheFestivalVerses
