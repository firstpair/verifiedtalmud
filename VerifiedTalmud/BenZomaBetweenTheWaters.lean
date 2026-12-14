import VerifiedTalmud.Catalog
/-! 15a:3–4. Heights are counted in fingerbreadths. The hovering is on the first day and the division on the second. The measure attributed to Mar Zutra or Rav Asi is not modeled. -/
namespace Talmud.BenZomaBetweenTheWaters
open Catalog

def paragraph3 : List String := ["ת\"ר", "מעשה", "ברבי", "יהושע", "בן", "חנניה", "שהיה", "עומד", "על", "גב", "מעלה", "בהר", "הבית", "וראהו", "בן", "זומא", "ולא", "עמד", "מלפניו", "אמר", "לו", "מאין", "ולאין", "בן", "זומא", "אמר", "לו", "צופה", "הייתי", "בין", "מים", "העליונים", "למים", "התחתונים", "ואין", "בין", "זה", "לזה", "אלא", "שלש", "אצבעות", "בלבד", "שנאמר", "(בראשית", "א,", "ב)", "ורוח", "אלהים", "מרחפת", "על", "פני", "המים", "כיונה", "שמרחפת", "על", "בניה", "ואינה", "נוגעת", "אמר", "להן", "רבי", "יהושע", "לתלמידיו", "עדיין", "בן", "זומא", "מבחוץ"]
def paragraph4 : List String := ["מכדי", "ורוח", "אלהים", "מרחפת", "על", "פני", "המים", "אימת", "הוי", "ביום", "הראשון", "הבדלה", "ביום", "שני", "הוא", "דהואי", "דכתיב", "(בראשית", "א,", "ו)", "ויהי", "מבדיל", "בין", "מים", "למים", "וכמה", "אמר", "רב", "אחא", "בר", "יעקב", "כמלא", "נימא", "ורבנן", "אמרי", "כי", "גודא", "דגמלא", "מר", "זוטרא", "ואיתימא", "רב", "אסי", "אמר", "כתרי", "גלימי", "דפריסי", "אהדדי", "ואמרי", "לה", "כתרי", "כסי", "דסחיפי", "אהדדי"]

def words : List String := paragraph3 ++ paragraph4


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 3).take 3 = ["יהושע", "בן", "חנניה"]) else
  if p = «shimon-b-zoma» then decide ((words.drop 14).take 2 = ["בן", "זומא"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 94).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (l u : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 38).take 4 = ["אלא", "שלש", "אצבעות", "בלבד"]) ∧
    (l + 3 = u → u - l = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h d : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 76).take 5 = ["ביום", "הראשון", "הבדלה", "ביום", "שני"]) ∧
    (h = 1 → d = 2 → d = h + 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BenZomaBetweenTheWaters
