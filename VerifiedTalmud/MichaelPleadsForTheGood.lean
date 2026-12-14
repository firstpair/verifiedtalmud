import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 77a:1–2. Ezekiel sees them with backs to the Sanctuary and faces to the east, bowing to the sun. The flags mark facing east and turning the back on the Temple. God told Michael that the nation sinned; Michael pleaded that its good men suffice; God answered that he would burn them and their good men. The first flag marks the plea, the second a decree that includes the good. -/
namespace Talmud.MichaelPleadsForTheGood
open Catalog

def paragraph1 : List String := ["שם", "מושב", "סמל", "הקנאה", "המקנה", "(יחזקאל", "ח,", "טז)", "ויבא", "אותי", "אל", "חצר", "בית", "ה'", "הפנימית", "והנה", "פתח", "היכל", "ה'", "בין", "האולם", "ובין", "המזבח", "כעשרים", "וחמשה", "איש", "אחוריהם", "אל", "היכל", "ה'", "ופניהם", "קדמה", "והמה", "משתחוים", "קדמה", "לשמש", "ממשמע", "שנאמר", "ופניהם", "קדמה", "איני", "יודע", "שאחוריהם", "אל", "היכל", "ה'", "אלא", "מה", "ת\"ל", "אחוריהם", "אל", "היכל", "ה'", "מלמד", "שהיו", "פורעין", "עצמן", "והיו", "מתריזין", "כלפי", "מטה"]
def paragraph2 : List String := ["אמר", "לו", "הקב\"ה", "למיכאל", "מיכאל", "סרחה", "אומתך", "אמר", "לפניו", "רבונו", "של", "עולם", "דיו", "לטובים", "שבהם", "אמר", "לו", "אני", "שורף", "אותם", "ולטובים", "שבהם", "מיד", "(יחזקאל", "י,", "ב)", "ויאמר", "(לאיש)", "לבוש", "הבדים", "ויאמר", "בוא", "אל", "בינות", "לגלגל", "אל", "תחת", "לכרוב", "ומלא", "חפניך", "גחלי", "אש", "מבינות", "לכרובים", "וזרוק", "על", "העיר", "ויבא", "לעיני", "מיד", "(יחזקאל", "י,", "ז)", "וישלח", "הכרוב", "את", "ידו", "מבינות", "לכרובים", "אל", "האש", "אשר", "בינות", "הכרובים", "וישא", "ויתן", "אל", "חפני", "לבוש", "הבדים", "ויקח", "ויצא"]

def words : List String := paragraph1 ++ paragraph2
abbrev idolatrous (facingEast backsToTemple : Bool) := facingEast && backsToTemple
abbrev goodSaveNation (pleaForGood decreeIncludesGood : Bool) := pleaForGood && !decreeIncludesGood

def inPassage (p : Person) : Bool :=
  if p = «michael» then decide ((words.drop 65).take 1 = ["מיכאל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «michael» = true ∧
     (words.drop 30).take 4 = ["ופניהם", "קדמה", "והמה", "משתחוים"]) ∧
    (idolatrous true true = true ∧ idolatrous f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    (inPassage «michael» = true ∧
     (words.drop 78).take 5 = ["אני", "שורף", "אותם", "ולטובים", "שבהם"]) ∧
    (goodSaveNation p true = false ∧ goodSaveNation true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MichaelPleadsForTheGood
