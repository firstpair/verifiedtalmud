import VerifiedTalmud.Catalog
/-! 19a:11–13. The first flag marks the extra word “full”; the second applies Rabbi Akiva’s reading of superfluous words. The flags select Rabbi Akiva and mark an explicit “except these”. -/
namespace Talmud.VowOfMyHeightAndARod
open Catalog

def paragraph11 : List String := ["אמר", "רב", "יהודה", "האומר", "קומתי", "עלי", "נותן", "שרביט", "שאינו", "נכפף", "מלא", "קומתי", "עלי", "נותן", "שרביט", "הנכפף", "מיתיבי", "קומתי", "עלי", "מלא", "קומתי", "עלי", "נותן", "שרביט", "שאינו", "נכפף"]
def paragraph12 : List String := ["הוא", "דאמר", "כר\"ע", "דדייק", "לישנא", "יתירא", "דתנן", "לא", "את", "הבור", "ולא", "[את]", "הדות", "אף", "ע\"פ", "שכתב", "עומקה", "ורומה", "וצריך", "ליקח", "לו", "דרך", "דברי", "ר\"ע"]
def paragraph13 : List String := ["וחכ\"א", "אינו", "צריך", "ומודה", "רבי", "עקיבא", "בזמן", "שאמר", "לו", "חוץ", "מאלו", "שאין", "צריך", "ליקח", "לו", "דרך", "אלמא", "כיון", "דלא", "צריך", "וקאמר", "לטפויי", "מילתא", "קאתי", "הכא", "נמי", "כיון", "דלא", "צריך", "וקאמר", "לטפויי", "מילתא", "קאתי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev rodBends (saidFull akivaReading : Bool) : Bool := saidFull && akivaReading
abbrev buysPath (akivaView saidExcept : Bool) : Bool := akivaView && !saidExcept

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 55).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 6 = ["מלא", "קומתי", "עלי", "נותן", "שרביט", "הנכפף"]) ∧
    (rodBends true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 53).take 13 = ["ומודה", "רבי", "עקיבא", "בזמן", "שאמר", "לו", "חוץ", "מאלו", "שאין", "צריך", "ליקח", "לו", "דרך"]) ∧
    (buysPath true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.VowOfMyHeightAndARod
