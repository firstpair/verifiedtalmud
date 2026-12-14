import VerifiedTalmud.Catalog
/-! 132b:3–4. The flags record her presence and her acceptance. Either one alone does not suffice. Rav Naḥman, asked by Rava to choose among three views, grounds the loss in her being made a partner among the sons. The baraita’s test fails without acceptance. -/
namespace Talmud.PartnerAmongSons
open Catalog

def paragraph3 : List String := ["וכי", "תימא", "כולה", "ר'", "יוסי", "היא", "והא", "תניא", "אמר", "רבי", "יהודה", "אימתי", "שהיתה", "שם", "וקבלה", "עליה", "אבל", "היתה", "שם", "ולא", "קבלה", "עליה", "קבלה", "עליה", "ולא", "היתה", "שם", "לא", "אבדה", "כתובתה", "תיובתא", "דכולהו", "תיובתא"]
def paragraph4 : List String := ["אמר", "ליה", "רבא", "לרב", "נחמן", "הא", "רב", "הא", "שמואל", "הא", "ר'", "יוסי", "בר'", "חנינא", "מר", "מאי", "סבירא", "ליה", "א\"ל", "שאני", "אומר", "כיון", "שעשאה", "שותף", "בין", "הבנים", "אבדה", "כתובתה"]

def words : List String := paragraph3 ++ paragraph4
abbrev lost (present accepted : Bool) := present && accepted
abbrev nahmanLost (partner : Bool) := partner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 3 = ["אמר", "רבי", "יהודה"]) else
  if p = «rava» then decide ((words.drop 35).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 36).take 2 = ["לרב", "נחמן"]) else
  if p = «rav» then decide ((words.drop 38).take 2 = ["הא", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 40).take 2 = ["הא", "שמואל"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 44).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (p a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 12).take 4 = ["שהיתה", "שם", "וקבלה", "עליה"]) ∧
    (lost p a = true ↔ p = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 54).take 7 = ["כיון", "שעשאה", "שותף", "בין", "הבנים", "אבדה", "כתובתה"]) ∧
    (nahmanLost true = true ∧ lost p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PartnerAmongSons
