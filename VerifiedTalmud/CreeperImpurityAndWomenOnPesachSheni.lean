import VerifiedTalmud.Catalog
/-! 93a:2–6. The first flag marks Rabbi Akiva’s view, the second impurity from a creeping animal. Rabbi Akiva: no; Rav Naḥman follows the view that one may. The first flag marks Rabbi Yose’s view, the second a woman. The baraita that includes women follows Rabbi Yose (rabbi-yose-b-chalafta); the other follows Rabbi Yehuda and Rabbi Shimon, written ר"י ור"ש and left unnamed. -/
namespace Talmud.CreeperImpurityAndWomenOnPesachSheni
open Catalog

def paragraph2 : List String := ["ורב", "נחמן", "אמר", "לך", "ר'", "עקיבא", "לטעמי'", "דקסבר", "אין", "שוחטין", "וזורקין", "על", "טמא", "שרץ", "ואנא", "סבירא", "ליה", "כמ\"ד", "שוחטין", "וזורקין", "על", "טמא", "שרץ"]
def paragraph3 : List String := ["ת\"ר", "אלו", "שעושין", "את", "השני", "הזבין", "והזבות", "המצורעין", "והמצורעות", "[ונדות]", "ובועלי", "נדות", "והיולדות", "השוגגין", "והאנוסין", "והמזידין", "וטמא", "ושהיה", "בדרך", "רחוקה"]
def paragraph4 : List String := ["א\"כ", "למה", "נאמר", "טמא", "למה", "נאמר", "דאי", "בעי", "למיעבד", "בראשון", "לא", "שבקינן", "ליה", "אלא", "א\"כ", "למה", "נאמר", "בדרך", "רחוקה", "לפוטרו", "מן", "הכרת", "וכמ\"ד", "הורצה"]
def paragraph5 : List String := ["אשה", "בשני", "מי", "מיחייבא", "והא", "תניא", "יכול", "לא", "יהו", "עושין", "את", "השני", "אלא", "טמא", "נפש", "ושהיה", "בדרך", "רחוקה", "זבין", "ומצורעין", "ובועלי", "נדות", "מנין", "ת\"ל", "(במדבר", "ט,", "י)", "איש", "איש"]
def paragraph6 : List String := ["לא", "קשיא", "הא", "ר'", "יוסי", "הא", "ר\"י", "ור\"ש"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev slaughterFor (akivaView impureFromCreeper : Bool) : Bool := !(akivaView && impureFromCreeper)
abbrev womanBrings (yoseView woman : Bool) : Bool := yoseView || !woman

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 3 = ["ורב", "נחמן", "אמר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 4).take 3 = ["ר'", "עקיבא", "לטעמי'"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 98).take 3 = ["הא", "ר'", "יוסי"]) else
  false

theorem textualCase (a c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 7 = ["דקסבר", "אין", "שוחטין", "וזורקין", "על", "טמא", "שרץ"]) ∧
    (slaughterFor a c = true ↔ (a = false ∨ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem consequence (y w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 96).take 5 = ["לא", "קשיא", "הא", "ר'", "יוסי"]) ∧
    (womanBrings y w = true ↔ (y = true ∨ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases w <;> decide

end Talmud.CreeperImpurityAndWomenOnPesachSheni
