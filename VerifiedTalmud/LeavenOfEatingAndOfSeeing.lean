import VerifiedTalmud.Catalog
/-! 29a:8–10. The first flag records that the eating prohibition is derived from the seeing prohibition, which covers only one’s own leaven; the second that the leaven is not his. Rava denies the derivation; Rav Aḥa bar Yaakov accepted it and later retracted. The first flag marks an act on a day whose violation is capital, as Shabbat; the second a day punished by karet, as Yom Kippur. He treats the second like the first. Rabbi Yoḥanan identifies him as the “some say” of the baraita. -/
namespace Talmud.LeavenOfEatingAndOfSeeing
open Catalog

def paragraph8 : List String := ["רבא", "אמר", "לוקה", "לא", "יליף", "רבי", "יהודה", "שאור", "דאכילה", "משאור", "דראייה", "ורב", "אחא", "בר", "יעקב", "אמר", "אינו", "לוקה", "יליף", "שאור", "דאכילה", "משאור", "דראייה"]
def paragraph9 : List String := ["והדר", "ביה", "רב", "אחא", "בר", "יעקב", "מההיא", "דתניא", "האוכל", "חמץ", "של", "הקדש", "במועד", "מעל", "ויש", "אומרים", "לא", "מעל"]
def paragraph10 : List String := ["מאן", "יש", "אומרים", "אמר", "רבי", "יוחנן", "רבי", "נחוניא", "בן", "הקנה", "היא", "דתניא", "ר'", "נחוניא", "בן", "הקנה", "היה", "עושה", "את", "יום", "הכפורים", "כשבת", "לתשלומין"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev flogged (derivesFromSeeing notHisOwn : Bool) := !(derivesFromSeeing && notHisOwn)
abbrev pays (capitalDay karetDay : Bool) := !capitalDay && !karetDay

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "לוקה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 3 = ["יליף", "רבי", "יהודה"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 11).take 5 = ["ורב", "אחא", "בר", "יעקב", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 44).take 4 = ["אמר", "רבי", "יוחנן", "רבי"]) else
  if p = «rabbi-nehunya-b-hakanah» then decide ((words.drop 54).take 4 = ["נחוניא", "בן", "הקנה", "היה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-nehunya-b-hakanah» = true ∧
     (words.drop 3).take 8 = ["לא", "יליף", "רבי", "יהודה", "שאור", "דאכילה", "משאור", "דראייה"]) ∧
    (flogged false o = true ∧ (flogged true o = true ↔ o = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s k : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-nehunya-b-hakanah» = true ∧
     (words.drop 57).take 7 = ["היה", "עושה", "את", "יום", "הכפורים", "כשבת", "לתשלומין"]) ∧
    (pays s k = true ↔ s = false ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases k <;> decide

end Talmud.LeavenOfEatingAndOfSeeing
