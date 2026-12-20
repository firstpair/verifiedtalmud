import VerifiedTalmud.Catalog
/-! 47a:3, 47a:9, 47a:21–22. In Rami bar Ḥama’s question, code animal, grain and flour separately. The first comparison preserves category. The second changes it. This does not resolve the offering question. Rabba bar bar Ḥana reports Rabbi Yoḥanan on the wind covering the blood. On Rav Pappa’s reading the duty revives when exposed. Compare the permanent-displacement hypothesis in this example only. Use the half-and-half answer on 47b. With two equal strips of width w, start measuring at the midpoint. The offset remains four from that point for every width. -/
namespace Talmud.WheatBloodAndTheSharedWall
open Catalog

def paragraph3 : List String := ["הכי", "השתא", "התם", "מעיקרא", "בהמה", "והשתא", "בהמה", "דשא", "הוא", "דאחיזא", "באנפה", "הכא", "מעיקרא", "חיטי", "והשתא", "קמחא"]
def paragraph9 : List String := ["והוינן", "בה", "כי", "חזר", "ונתגלה", "מאי", "הוי", "הואיל", "ואידחי", "אידחי"]
def paragraph21 : List String := ["מתני׳", "מי", "שהיה", "ביתו", "סמוך", "לעבודת", "כוכבים", "ונפל", "אסור", "לבנותו", "כיצד", "יעשה", "כונס", "בתוך", "שלו", "ארבע", "אמות", "ובונה"]
def paragraph22 : List String := ["שלו", "ושל", "עבודת", "כוכבים"]
def context46bp10 : List String := ["בעי", "רמי", "בר", "חמא", "המשתחוה", "לקמת", "חטים", "מהו", "למנחות", "יש", "שינוי", "בנעבד", "או", "אין", "שינוי", "בנעבד"]
def context47ap8 : List String := ["תפשוט", "ליה", "מדתנן", "כיסהו", "ונתגלה", "פטור", "מלכסות", "כיסהו", "הרוח", "חייב", "לכסות", "ואמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "לא", "שנו", "אלא", "שחזר", "ונתגלה", "אבל", "לא", "חזר", "ונתגלה", "פטור", "מלכסות"]
def context47ap10 : List String := ["וא\"ר", "פפא", "זאת", "אומרת", "אין", "דיחוי", "אצל", "מצות"]
def context47bp1 : List String := ["נידון", "מחצה", "על", "מחצה"]
def words : List String := paragraph3 ++ paragraph9 ++ paragraph21 ++ paragraph22

def sameKind (before after : Nat) := before == after
def duties (wind uncovered permanent : Bool) := wind && uncovered && !permanent
def required : Nat := 4

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((context46bp10.drop 0).take 4 = ["בעי", "רמי", "בר", "חמא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((context47ap8.drop 12).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context47ap8.drop 17).take 1 = ["יוחנן"]) else
  if p = «rav-pappa» then decide ((context47ap10.drop 1).take 1 = ["פפא"]) else
  false

theorem change :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 3).take 4 = ["מעיקרא", "בהמה", "והשתא", "בהמה"] ∧
     (words.drop 12).take 4 = ["מעיקרא", "חיטי", "והשתא", "קמחא"]) ∧
    (sameKind 0 0 = true ∧ sameKind 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem returnDuty (uncovered : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (context47ap8.drop 7).take 4 = ["כיסהו", "הרוח", "חייב", "לכסות"] ∧
     (words.drop 18).take 5 = ["כי", "חזר", "ונתגלה", "מאי", "הוי"] ∧
     (words.drop 23).take 3 = ["הואיל", "ואידחי", "אידחי"]) ∧
    (duties true uncovered false ≠ duties true uncovered true ↔ uncovered = true) := by
  refine ⟨by decide, ?_⟩
  cases uncovered <;> decide

theorem setback (w : Nat) :
    ((context47bp1.drop 0).take 4 = ["נידון", "מחצה", "על", "מחצה"] ∧
     (words.drop 38).take 6 = ["כונס", "בתוך", "שלו", "ארבע", "אמות", "ובונה"] ∧
     (words.drop 44).take 4 = ["שלו", "ושל", "עבודת", "כוכבים"]) ∧
    (w + required - w = 4 ∧ 2*w - w = w) := by
  refine ⟨by decide, ?_⟩
  unfold required
  omega

end Talmud.WheatBloodAndTheSharedWall
