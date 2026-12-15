import VerifiedTalmud.Catalog
/-! 104a:4–6. Read the legs of gimel and dalet as initiative and availability. The turned face adds privacy as a separate condition. Count the two prompts to humility separately, as the children’s interpretation explicitly does. -/
namespace Talmud.TheChildrenOnGivingAndHumility
open Catalog

def paragraph4 : List String := ["אמרי", "ליה", "רבנן", "לריב\"ל", "אתו", "דרדקי", "האידנא", "לבי", "מדרשא", "ואמרו", "מילי", "דאפילו", "בימי", "יהושע", "בן", "נו\"ן", "לא", "איתמר", "כוותייהו", "אל\"ף", "בי\"ת", "אלף", "בינה", "גימ\"ל", "דל\"ת", "גמול", "דלים", "מ\"ט", "פשוטה", "כרעיה", "דגימ\"ל", "לגבי", "דל\"ת", "שכן", "דרכו", "של", "גומל", "חסדים", "לרוץ", "אחר", "דלים", "ומ\"ט", "פשוטה", "כרעיה", "דדל\"ת", "לגבי", "גימ\"ל", "דלימציה", "ליה", "נפשיה", "ומ\"ט", "מהדר", "אפיה", "דדל\"ת", "מגימ\"ל", "דליתן", "ליה", "בצינעה", "כי", "היכי", "דלא", "ליכסיף", "מיניה"]
def paragraph5 : List String := ["ה\"ו", "זה", "שמו", "של", "הקב\"ה", "ז\"ח", "ט\"י", "כ\"ל", "ואם", "אתה", "עושה", "כן", "הקב\"ה", "זן", "אותך", "וחן", "אותך", "ומטיב", "לך", "ונותן", "לך", "ירושה", "וקושר", "לך", "כתר", "לעוה\"ב", "מ\"ם", "פתוחה", "מ\"ם", "סתומה", "מאמר", "פתוח", "מאמר", "סתום", "נו\"ן", "כפופה", "נו\"ן", "פשוטה", "נאמן", "כפוף", "נאמן", "פשוט"]
def paragraph6 : List String := ["ס\"ע", "סמוך", "עניים", "ל\"א", "סימנין", "עשה", "בתורה", "וקנה", "אותה", "פ'", "כפופה", "פ'", "פשוטה", "פה", "פתוח", "פה", "סתום", "צד\"י", "כפופה", "וצד\"י", "פשוטה", "צדיק", "כפוף", "צדיק", "פשוט", "היינו", "נאמן", "כפוף", "נאמן", "פשוט", "הוסיף", "לך", "הכתוב", "כפיפה", "על", "כפיפתו", "מכאן", "שנתנה", "התורה", "במנוד", "ראש"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev encounter (pursues available discreet : Bool) := (pursues && available, pursues && available && discreet)
abbrev bows (nun tsadi : Bool) : Nat := (if nun then 1 else 0) + (if tsadi then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 3).take 1 = ["לריב\"ל"]) else
  if p = «joshua» then decide ((words.drop 13).take 3 = ["יהושע", "בן", "נו\"ן"]) else
  false

theorem textualCase (p a d : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 25).take 2 = ["גמול", "דלים"] ∧
     (words.drop 38).take 3 = ["לרוץ", "אחר", "דלים"] ∧
     (words.drop 47).take 3 = ["דלימציה", "ליה", "נפשיה"] ∧
     (words.drop 55).take 3 = ["דליתן", "ליה", "בצינעה"]) ∧
    (encounter p a d = (true,false) ↔ p = true ∧ a = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 97).take 8 = ["נו\"ן", "כפופה", "נו\"ן", "פשוטה", "נאמן", "כפוף", "נאמן", "פשוט"] ∧
     (words.drop 126).take 4 = ["צדיק", "כפוף", "צדיק", "פשוט"] ∧
     (words.drop 135).take 6 = ["הוסיף", "לך", "הכתוב", "כפיפה", "על", "כפיפתו"]) ∧
    (bows true true = bows true false + 1 ∧ bows true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheChildrenOnGivingAndHumility
