import VerifiedTalmud.Catalog
/-! 10b:8, 10b:9–10, 10b:11–12, 10b:13. For an animal already permanently blemished at dedication, assume the ordinary conditions of liability. Contrast the value restriction before and after redemption. Apply the concern about weakening the fetus to work alone, with its value sanctified. The comparison with released animals supplies the temporal limit. Model existing offspring status and a fresh act as alternative grounds. If the first already holds, the observed status cannot distinguish the two possibilities for the second. Compare the view allowing offspring to serve as sources of substitution with the cited denial. Keep the initial exclusion in the womb common to the two accounts. -/
namespace Talmud.ValueSanctityAndOffspring
open Catalog

def paragraph8 : List String := ["אמר", "ליה", "אין", "והתנן", "כל", "קדשים", "שקדם", "מום", "קבוע", "להקדישן", "ונפדו", "חייבין", "בבכורה", "ובמתנות", "טעמא", "דלאחר", "שנפדו", "דחייבין", "אבל", "קודם", "שנפדו", "פטורין", "[אלמא]", "דאלימא", "קדושת", "דמים", "דמפקע", "ליה", "מבכורה"]
def paragraph9 : List String := ["איתיביה", "האומר", "מה", "שבמעיה", "של", "זו", "עולה", "מותרת", "בגיזה", "ואסורה", "בעבודה", "משום", "כחוש", "עובר", "שבה", "אמר", "ליה", "הא", "נמי", "קדושת", "דמים"]
def paragraph10 : List String := ["ומי", "אלימא", "קדושת", "דמים", "דאסירא", "ליה", "בעבודה", "אמר", "ליה", "אין", "והתנן", "יוצאין", "לחולין", "ליגזז", "וליעבד", "טעמא", "משום", "דנפדו", "הא", "קודם", "שנפדו", "אסורין", "בעבודה", "אלמא", "קדושת", "דמים", "אסורין", "ליה", "בעבודה"]
def paragraph11 : List String := ["איתיביה", "אין", "ממירין", "לא", "אברין", "בעוברין", "ולא", "עוברין", "באברין", "אימורי", "הוא", "דלא", "מימר", "הא", "מיקדש", "קדשי"]
def paragraph12 : List String := ["אמר", "ליה", "בולדי", "קדשים", "הוא", "דקדישי", "וקיימי"]
def paragraph13 : List String := ["אי", "ולד", "קדשים", "במעי", "אמן", "הוא", "דלא", "עבדין", "הא", "אבראי", "עבדין", "והא", "תניא", "אין", "הולד", "עושה", "תמורה"]
def context10bp6 : List String := ["יתיב", "ר'", "זירא", "וקאמר", "להא", "שמעתא", "איתיביה", "ר'", "ירמיה", "לרבי", "זירא", "כיצד", "מערימין", "על", "הבכור", "המבכרת", "שהיתה", "מעוברת", "אומר", "מה", "שבמעיה", "של", "זו", "עולה", "ילדה", "זכר", "הרי", "זו", "עולה", "אלמא", "קדוש", "עובר"]
def context10bp7 : List String := ["אמר", "ליה", "כי", "מתניא", "ההיא", "בקדושת", "דמים", "מי", "אלימא", "קדושת", "דמים", "דקא", "מפקעא", "ליה", "מן", "הבכורה"]
def context10bp14 : List String := ["הא", "מני", "רבי", "יהודה", "היא", "דאמר", "הולד", "עושה", "תמורה"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13

def restricted (valueOnly redeemed : Bool) := valueOnly && !redeemed
def substituteSource (inWomb extendsToOffspring : Bool) :=
  !inWomb && extendsToOffspring

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context10bp6.drop 0).take 3 = ["יתיב", "ר'", "זירא"]) else
  if p = «rabbi-yirmeyah» then decide ((context10bp6.drop 6).take 3 = ["איתיביה", "ר'", "ירמיה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context10bp14.drop 2).take 3 = ["רבי", "יהודה", "היא"]) else
  false

theorem untilRedemption (r : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (context10bp7.drop 2).take 5 = ["כי", "מתניא", "ההיא", "בקדושת", "דמים"] ∧
     (words.drop 14).take 4 = ["טעמא", "דלאחר", "שנפדו", "דחייבין"]) ∧
    (restricted true r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem workAndShearing (r work : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 36).take 4 = ["מותרת", "בגיזה", "ואסורה", "בעבודה"] ∧
     (words.drop 68).take 5 = ["הא", "קודם", "שנפדו", "אסורין", "בעבודה"]) ∧
    ((restricted true r && work) ≠ restricted true r ↔ work = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases work <;> decide

theorem alreadyConsecrated (old : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 88).take 7 = ["אימורי", "הוא", "דלא", "מימר", "הא", "מיקדש", "קדשי"] ∧
     (words.drop 97).take 5 = ["בולדי", "קדשים", "הוא", "דקדישי", "וקיימי"]) ∧
    ((old || true) = (old || false) ↔ old = true) := by
  refine ⟨by decide, ?_⟩
  cases old <;> decide

theorem afterBirth (w : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 110).take 9 = ["הא", "אבראי", "עבדין", "והא", "תניא", "אין", "הולד", "עושה", "תמורה"]) ∧
    (substituteSource w true ≠ substituteSource w false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ValueSanctityAndOffspring
