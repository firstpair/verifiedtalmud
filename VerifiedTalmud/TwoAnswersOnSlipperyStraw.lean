import VerifiedTalmud.Catalog
/-! 30a:21, 30a:28. Rabbi Yehuda cites a seasonal privilege from Joshua. Rav Naḥman puts the mishna outside that season. Compare liability once damage occurs, assuming the privilege otherwise applies. The answer on 30b distinguishes slippery straw and hay from ordinary fertilizer. Retain liability outside the season and compare the material qualification with the timing test alone. -/
namespace Talmud.TwoAnswersOnSlipperyStraw
open Catalog

def paragraph21 : List String := ["גמ׳", "לימא", "מתני'", "דלא", "כר'", "יהודה"]
def paragraph28 : List String := ["רב", "אשי", "אמר"]
def context30ap22 : List String := ["דתניא", "ר'", "יהודה", "אומר", "בשעת", "הוצאת", "זבלים", "אדם", "מוציא", "זבלו", "לרה\"ר", "וצוברו", "כל", "שלשים", "יום", "כדי", "שיהא", "נישוף", "ברגלי", "אדם", "וברגלי", "בהמה", "שעל", "מנת", "כן", "הנחיל", "יהושע", "את", "הארץ"]
def context30ap27 : List String := ["אמר", "רב", "נחמן", "מתני'", "שלא", "בשעת", "הוצאת", "זבלים", "ור'", "יהודה", "היא"]
def context30ap19 : List String := ["מתני׳", "המוציא", "את", "תבנו", "וקשו", "לרה\"ר", "לזבלים", "והוזק", "בהן", "אחר", "חייב", "בנזקו", "וכל", "הקודם", "בהן", "זכה", "רשב\"ג", "אומר", "כל", "המקלקלין", "ברה\"ר", "והזיקו", "חייבין", "לשלם", "וכל", "הקודם", "בהן", "זכה"]
def context30bp1 : List String := ["תבנו", "וקשו", "תנן", "משום", "דמשרקי:"]
def words : List String := paragraph21 ++ paragraph28

def timing (inSeason : Bool) := !inSeason
def material (inSeason slippery : Bool) := !inSeason || slippery

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["כר'", "יהודה"]) else
  if p = «joshua» then decide ((context30ap22.drop 25).take 4 = ["הנחיל", "יהושע", "את", "הארץ"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context30ap27.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rav-ashi» then decide ((words.drop 6).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem season (season : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «joshua» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context30ap19.drop 1).take 6 = ["המוציא", "את", "תבנו", "וקשו", "לרה\"ר", "לזבלים"] ∧
     (words.drop 1).take 5 = ["לימא", "מתני'", "דלא", "כר'", "יהודה"]) ∧
    (timing false = true ∧ (timing season = false ↔ season = true)) := by
  refine ⟨by decide, ?_⟩
  cases season <;> decide

theorem surface (season slippery : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context30bp1.drop 3).take 2 = ["משום", "דמשרקי:"] ∧
     (words.drop 6).take 3 = ["רב", "אשי", "אמר"]) ∧
    ((material season slippery ≠ timing season ↔ season = true ∧ slippery = true)) := by
  refine ⟨by decide, ?_⟩
  cases season <;> cases slippery <;> decide

end Talmud.TwoAnswersOnSlipperyStraw
