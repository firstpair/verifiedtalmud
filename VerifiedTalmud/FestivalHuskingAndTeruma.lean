import VerifiedTalmud.Catalog
/-! 12b:18–19. Abaye challenges Rava. For the case of stalks brought in for husking from the outset, the challenged example needs both permission to husk and an obligation to separate. The initial answer at 13a:1–2 contrasts Rabbi’s obligation and Rabbi Yosei son of Rabbi Yehuda’s exemption. Restrict this comparison to the stated initial purpose. A subsequent change of intention is a further objection. -/
namespace Talmud.FestivalHuskingAndTeruma
open Catalog

def paragraph18 : List String := ["א\"כ", "מצינו", "תרומה", "שזכאי", "בהרמתה", "ותנן", "לא", "אם", "אמרתם", "בתרומה", "שאינו", "זכאי", "בהרמתה", "וכו'"]
def paragraph19 : List String := ["לא", "קשיא"]

def words : List String := paragraph18 ++ paragraph19
def context12bp14 : List String := ["אושפזיכניה", "דרבא", "בר", "רב", "חנן", "הוה", "ליה", "אסורייתא", "דחרדלא", "א\"ל", "מהו", "לפרוכי", "ומיכל", "מנייהו", "ביו\"ט", "לא", "הוה", "בידיה", "אתא", "לקמיה", "דרבא", "א\"ל", "מוללין", "מלילות", "ומפרכין", "קטניות", "ביו\"ט"]
def context12bp15 : List String := ["איתיביה", "אביי", "המולל", "מלילות", "מערב", "שבת", "למחר", "מנפח", "מיד", "ליד", "ואוכל", "אבל", "לא", "בקנון", "ולא", "בתמחוי"]
def context13ap1 : List String := ["הא", "רבי", "הא", "ר'", "יוסי", "בר'", "יהודה", "דתניא", "הכניס", "שבלין", "לעשות", "מהן", "עיסה", "אוכל", "מהן", "עראי", "ופטור"]
def context13ap2 : List String := ["למוללן", "במלילות", "רבי", "מחייב", "ור'", "יוסי", "ברבי", "יהודה", "פוטר"]
def obligated (rabbi huskIntended : Bool) := huskIntended && rabbi
def exampleCase (permitsHusking rabbi huskIntended : Bool) :=
  permitsHusking && obligated rabbi huskIntended
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context12bp14.drop 19).take 2 = ["לקמיה", "דרבא"]) else
  if p = «abaye» then decide ((context12bp15.drop 0).take 2 = ["איתיביה", "אביי"]) else
  if p = «rabi» then decide ((context13ap1.drop 0).take 2 = ["הא", "רבי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((context13ap1.drop 3).take 4 = ["ר'", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (allowed obligates : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 4 = ["מצינו", "תרומה", "שזכאי", "בהרמתה"] ∧
     (words.drop 10).take 3 = ["שאינו", "זכאי", "בהרמתה"]) ∧
    (exampleCase allowed obligates true = true ↔ allowed = true ∧ obligates = true) := by
  refine ⟨by decide, ?_⟩
  cases allowed <;> cases obligates <;> decide

theorem consequence (intent : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 14).take 2 = ["לא", "קשיא"]) ∧
    (((context13ap2.drop 0).take 9 = ["למוללן", "במלילות", "רבי", "מחייב", "ור'", "יוסי", "ברבי", "יהודה", "פוטר"]) ∧ (exampleCase true true intent ≠ exampleCase true false intent ↔ intent = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases intent <;> decide

end Talmud.FestivalHuskingAndTeruma
