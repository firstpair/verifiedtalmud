import VerifiedTalmud.Catalog
/-! 4a:5, 4a:8–10, 4a:16. Restrict possible identification to seeing the choice or recognizing a mark. Rav Menashe and Rav Mesharshiyya address these separately. Both precautions are necessary in the worst case. This addresses recognition only, without drawing a statistical inference from one sample. The five cited details motivate the comparison with slaughter of birds. In the proposed inference established practice can suffice even without an explicit written clause. The matza debate follows. Condition on an established practice, as the objection to the wording suggests. In the final comparison the first authority still needs explicit writing while Rabban Shimon ben Gamliel accepts the established practice. This reverses which premise is held fixed. -/
namespace Talmud.AHiddenSelectionAndAnUnwrittenRule
open Catalog

def paragraph5 : List String := ["כיוצא", "בו", "מצא", "בידו", "דקוריא", "של", "צפרין", "קוטע", "ראשו", "כו'", "אמאי", "ליחוש", "דלמא", "האי", "הוא", "דהוה", "שחיט", "שפיר"]
def paragraph8 : List String := ["ודלמא", "קסברי", "כותים", "אין", "שחיטה", "לעוף", "מן", "התורה"]
def paragraph9 : List String := ["ולטעמיך", "שהייה", "דרסה", "חלדה", "הגרמה", "ועיקור", "מי", "כתיבן"]
def paragraph10 : List String := ["אלא", "כיון", "דאחזיקו", "בהו", "אחזיקו", "בהו", "ה\"נ", "כיון", "דאחזיקו", "אחזיקו"]
def paragraph16 : List String := ["אי", "הכי", "כל", "מצוה", "שהחזיקו", "בה", "כותים", "אם", "החזיקו", "מיבעי", "ליה"]
def context4ap6 : List String := ["אמר", "רב", "מנשה", "(סימן", "מכני\"ס", "איזמ\"ל", "בזכרי\"ם)", "במכניסן", "תחת", "כנפיו"]
def context4ap7 : List String := ["ודלמא", "סימנא", "הוה", "יהיב", "ליה", "בגויה", "אמר", "רב", "משרשיא", "דממסמס", "ליה", "מסמוסי"]
def context4ap15 : List String := ["רשב\"ג", "אומר", "כל", "מצוה", "שהחזיקו", "בה", "כותים", "הרבה", "מדקדקין", "בה", "יותר", "מישראל", "היינו", "ת\"ק", "איכא", "בינייהו", "דכתיבא", "ולא", "אחזיקו", "בה", "ת\"ק", "סבר", "כיון", "דכתיבא", "אע\"ג", "דלא", "אחזיקו", "בה", "ורשב\"ג", "סבר", "אי", "אחזוק", "אין", "אי", "לא", "אחזוק", "לא"]
def context4ap17 : List String := ["אלא", "איכא", "בינייהו", "דלא", "כתיבא", "ואחזיקו", "בה", "תנא", "קמא", "סבר", "כיון", "דלא", "כתיבא", "אע\"ג", "דאחזיקו", "בה", "נמי", "לא", "רשב\"ג", "סבר", "כיון", "דאחזוק", "אחזוק"]
def context4ap11 : List String := ["ואחזוק", "ולא", "אחזוק", "בדלא", "כתיבא", "תנאי", "היא", "דתניא", "מצת", "כותי", "מותרת", "ואדם", "יוצא", "בה", "ידי", "חובתו", "בפסח"]
def words : List String := paragraph5 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph16

def identify (saw mark concealed obscured : Bool) := (saw && !concealed) || (mark && !obscured)
def relyOn (written practice : Bool) := written && practice
def rules := ["שהייה", "דרסה", "חלדה", "הגרמה", "ועיקור"]

def inPassage (p : Person) : Bool :=
  if p = «rav-menashe» then decide ((context4ap6.drop 1).take 2 = ["רב", "מנשה"]) else
  if p = «rav-mesharshiya» then decide ((context4ap7.drop 7).take 2 = ["רב", "משרשיא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context4ap15.drop 0).take 1 = ["רשב\"ג"]) else
  false

theorem selectedBird (hidden blurred : Bool) :
    (inPassage «rav-menashe» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 11).take 7 = ["ליחוש", "דלמא", "האי", "הוא", "דהוה", "שחיט", "שפיר"]) ∧
    (identify true true hidden blurred = false ↔ hidden = true ∧ blurred = true) := by
  refine ⟨by decide, ?_⟩
  cases hidden <;> cases blurred <;> decide

theorem practice (written practice : Bool) :
    ((context4ap11.drop 8).take 3 = ["מצת", "כותי", "מותרת"] ∧
     (words.drop 21).take 5 = ["אין", "שחיטה", "לעוף", "מן", "התורה"] ∧
     (words.drop 27).take 7 = ["שהייה", "דרסה", "חלדה", "הגרמה", "ועיקור", "מי", "כתיבן"] ∧
     (words.drop 40).take 4 = ["ה\"נ", "כיון", "דאחזיקו", "אחזיקו"]) ∧
    (rules.length = 5 ∧ (practice ≠ relyOn written practice ↔ practice = true ∧ written = false)) := by
  refine ⟨by decide, ?_⟩
  cases written <;> cases practice <;> decide

theorem wording (written : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context4ap17.drop 3).take 4 = ["דלא", "כתיבא", "ואחזיקו", "בה"] ∧
     (words.drop 46).take 9 = ["כל", "מצוה", "שהחזיקו", "בה", "כותים", "אם", "החזיקו", "מיבעי", "ליה"]) ∧
    ((relyOn written true ≠ true ↔ written = false) ∧ relyOn written false = false) := by
  refine ⟨by decide, ?_⟩
  cases written <;> decide

end Talmud.AHiddenSelectionAndAnUnwrittenRule
