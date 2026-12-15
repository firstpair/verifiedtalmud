import VerifiedTalmud.Catalog
/-! 5b:22–24. The first flag says the bed lies north to south, the second that one adds Rav Naḥman bar Yitzḥak’s blessing. Rabbi Ḥama son of Rabbi Ḥanina says in the name of Rabbi Yitzḥak: male children. Rav Naḥman bar Yitzḥak adds that his wife will not miscarry, so two blessings follow. -/
namespace Talmud.BedNorthToSouthAndNoMiscarriage
open Catalog

def paragraph22 : List String := ["ועל", "מטתי", "שתהא", "נתונה", "בין", "צפון", "לדרום"]
def paragraph23 : List String := ["דא\"ר", "חמא", "ברבי", "חנינא", "אמר", "רבי", "יצחק", "כל", "הנותן", "מטתו", "בין", "צפון", "לדרום", "הויין", "ליה", "בנים", "זכרים", "שנאמר", "(תהלים", "יז,", "יד)", "וצפונך", "תמלא", "בטנם", "ישבעו", "בנים"]
def paragraph24 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "אף", "אין", "אשתו", "מפלת", "נפלים", "כתיב", "הכא", "וצפונך", "תמלא", "בטנם", "וכתיב", "התם", "(בראשית", "כה,", "כד)", "וימלאו", "ימיה", "ללדת", "והנה", "תומים", "בבטנה:"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev bedBlessings (northSouth nachmanAddition : Bool) : Nat := if northSouth then (if nachmanAddition then 2 else 1) else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 8).take 3 = ["חמא", "ברבי", "חנינא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 12).take 2 = ["רבי", "יצחק"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 33).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 14).take 10 = ["כל", "הנותן", "מטתו", "בין", "צפון", "לדרום", "הויין", "ליה", "בנים", "זכרים"]) ∧
    (bedBlessings true false = 1 ∧ bedBlessings false true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 38).take 5 = ["אף", "אין", "אשתו", "מפלת", "נפלים"]) ∧
    (bedBlessings true true = n → n = 2) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [bedBlessings] at h
  omega

end Talmud.BedNorthToSouthAndNoMiscarriage
