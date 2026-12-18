import VerifiedTalmud.Catalog
/-! 26a:1–11. The flag says whether he severed the legs before collecting the blood. Rav Hisda in the name of Avimi answers Rabbi Zeira’s blemish objection. The flag says whether it is of the most sacred order. -/
namespace Talmud.SeveredBeforeCollection
open Catalog

def paragraph1 : List String := ["שחט", "ואחר", "כך", "חתך", "פסולה"]
def paragraph2 : List String := ["חתך", "ואח\"כ", "שחט", "כשרה", "בעל", "מום", "קא", "מקריב", "אלא", "אימא", "[חתך", "ואח\"כ", "קיבל", "כשרה]", "קיבל", "ואח\"כ", "חתך", "פסולה"]
def paragraph3 : List String := ["חתך", "ואח\"כ", "קיבל", "כשרה", "והא", "א\"ר", "זירא", "הצורם", "אזן", "בבכור", "ואח\"כ", "קיבל", "דמו", "פסול", "שנאמר", "ולקח", "מדם", "הפר", "פר", "שהיה", "כבר"]
def paragraph4 : List String := ["א\"ר", "חסדא", "אמר", "אבימי", "חותך", "באבר", "עד", "שמגיע", "לעצם"]
def paragraph5 : List String := ["קיבל", "ואח\"כ", "חתך", "פסולה", "שמעת", "מינה", "דם", "המובלע", "באברים", "דם", "הוא"]
def paragraph6 : List String := ["דלמא", "משום", "שמנונית"]
def paragraph7 : List String := ["שמעת", "מינה", "בשר", "קדשים", "קלים", "שיצא", "לפני", "זריקת", "דם", "פסול"]
def paragraph8 : List String := ["דלמא", "בקדשי", "קדשים"]
def paragraph9 : List String := ["ת\"ר", "קדשי", "קדשים", "שחיטתן", "בצפון", "וקבול", "דמן", "בכלי", "שרת", "בצפון", "עמד", "בדרום", "והושיט", "ידו", "לצפון", "ושחט", "שחיטתו", "כשרה", "קיבל", "קבלתו", "פסולה", "הכניס", "ראשו", "ורובו", "כאילו", "נכנס", "כולו", "פרכסה", "ויצתה", "לדרום", "וחזרה", "כשרה"]
def paragraph10 : List String := ["קדשים", "קלים", "שחיטתן", "בפנים", "וקיבול", "דמן", "בכלי", "שרת", "בפנים", "עמד", "בחוץ", "והכניס", "ידו", "לפנים", "ושחט", "שחיטתו", "כשרה", "קיבל", "קבלתו", "פסולה", "הכניס", "ראשו", "ורובו", "כאילו", "לא", "נכנס", "פרכסה", "ויצתה", "לחוץ", "וחזרה", "פסולה", "שמע", "מינה", "בשר", "קדשים", "קלים", "שיצא", "לפני", "זריקת", "דמים", "פסולים"]
def paragraph11 : List String := ["דילמא", "באליה", "ויותרת", "הכבד", "ושתי", "כליות"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev fit2213 (severedFirst : Bool) := severedFirst
abbrev returned2213 (mostSacred : Bool) := mostSacred

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 29).take 1 = ["זירא"]) else
  if p = «rav-chisda» then decide ((words.drop 45).take 1 = ["חסדא"]) else
  if p = «avimi» then decide ((words.drop 47).take 1 = ["אבימי"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 23).take 4 = ["חתך", "ואח\"כ", "קיבל", "כשרה"]) ∧
    (fit2213 true = true ∧ fit2213 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 138).take 5 = ["פרכסה", "ויצתה", "לחוץ", "וחזרה", "פסולה"]) ∧
    (returned2213 m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SeveredBeforeCollection
