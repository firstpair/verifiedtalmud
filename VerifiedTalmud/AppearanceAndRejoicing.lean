import VerifiedTalmud.Catalog
/-! 2b:1–2, 2b:3–5, 2b:6, 2b:8. Each existing status blocks one of the two marriage options. Under the agreed remedy, full freedom with a note for the other half removes the bar to a free spouse. Model the distinctions used here, with all other capacities assumed. Absence of both faculties is exactly the case lacking the second duty. Use the reconstruction attributed to Ravina or alternatively Rava. Separate appearance and rejoicing for a speaker who cannot hear. Read through the continuation. The two single impairments give the same obligations. Absence of both removes rejoicing too. -/
namespace Talmud.AppearanceAndRejoicing
open Catalog

def paragraph1 : List String := ["תקנתם", "את", "רבו", "ואת", "עצמו", "לא", "תקנתם", "לישא", "שפחה", "אינו", "יכול", "בת", "חורין", "אינו", "יכול"]
def paragraph2 : List String := ["ליבטיל", "והלא", "לא", "נברא", "העולם", "אלא", "לפריה", "ורביה", "שנאמר", "(ישעיהו", "מה,", "יח)", "לא", "תהו", "בראה", "לשבת", "יצרה", "אלא", "מפני", "תיקון", "העולם", "כופין", "את", "רבו", "ועושה", "אותו", "בן", "חורין", "וכותב", "לו", "שטר", "על", "חצי", "דמיו", "וחזרו", "בית", "הלל", "להורות", "כדברי", "בית", "שמאי:"]
def paragraph3 : List String := ["חוץ", "מחרש", "שוטה", "וקטן", "כו':", "קתני", "חרש", "דומיא", "דשוטה", "וקטן", "מה", "שוטה", "וקטן", "דלאו", "בני", "דעה", "אף", "חרש", "דלאו", "בר", "דעה", "הוא", "וקא", "משמע", "לן", "כדתנן", "חרש", "שדיברו", "חכמים", "בכל", "מקום", "שאינו", "שומע", "ואינו", "מדבר", "הא", "מדבר", "ואינו", "שומע", "שומע", "ואינו", "מדבר", "חייב"]
def paragraph4 : List String := ["תנינא", "להא", "דתנו", "רבנן", "המדבר", "ואינו", "שומע", "זהו", "חרש", "שומע", "ואינו", "מדבר", "זהו", "אלם", "זה", "וזה", "הרי", "הן", "כפקחין", "לכל", "דבריהם"]
def paragraph5 : List String := ["וממאי", "דמדבר", "ואינו", "שומע", "זהו", "חרש", "שומע", "ואינו", "מדבר", "זהו", "אלם", "דכתיב", "(תהלים", "לח,", "יד)", "ואני", "כחרש", "לא", "אשמע", "וכאלם", "לא", "יפתח", "פיו", "ואיבעית", "אימא", "כדאמרי", "אינשי", "אישתקיל", "מילוליה:"]
def paragraph6 : List String := ["מדבר", "ואינו", "שומע", "שומע", "ואינו", "מדבר", "חייב:", "והתניא", "מדבר", "ואינו", "שומע", "שומע", "ואינו", "מדבר", "פטור"]
def paragraph8 : List String := ["תניא", "נמי", "הכי", "הכל", "חייבין", "בראייה", "ובשמחה", "חוץ", "מחרש", "המדבר", "ואינו", "שומע", "שומע", "ואינו", "מדבר", "שפטורין", "מן", "הראייה", "ואף", "על", "פי", "שפטור", "מן", "הראייה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph8
def context2ap8 : List String := ["אמרו", "להם", "בית", "שמאי"]
def context2bp2 : List String := ["ליבטיל", "והלא", "לא", "נברא", "העולם", "אלא", "לפריה", "ורביה", "שנאמר", "(ישעיהו", "מה,", "יח)", "לא", "תהו", "בראה", "לשבת", "יצרה", "אלא", "מפני", "תיקון", "העולם", "כופין", "את", "רבו", "ועושה", "אותו", "בן", "חורין", "וכותב", "לו", "שטר", "על", "חצי", "דמיו", "וחזרו", "בית", "הלל", "להורות", "כדברי", "בית", "שמאי:"]
def context2bp7 : List String := ["אמר", "רבינא", "ואיתימא", "רבא", "חסורי", "מיחסרא", "והכי", "קתני", "הכל", "חייבין", "בראייה", "ובשמחה", "חוץ", "מחרש", "המדבר", "ואינו", "שומע", "שומע", "ואינו", "מדבר", "שפטור", "מן", "הראייה", "ואע\"פ", "שפטור", "מן", "הראייה", "חייב", "בשמחה", "ואת", "שאינו", "לא", "שומע", "ולא", "מדבר", "ושוטה", "וקטן", "פטור", "אף", "מן", "השמחה", "הואיל", "ופטורים", "מכל", "מצות", "האמורות", "בתורה"]
def context3ap1 : List String := ["חייב", "בשמחה", "ואת", "שאינו", "לא", "שומע", "ולא", "מדבר", "ושוטה", "וקטן", "פטורין", "אף", "מן", "השמחה", "הואיל", "ופטורין", "מכל", "מצות", "האמורות", "בתורה", "מאי", "שנא", "לענין", "ראיה", "דפטירי", "ומאי", "שנא", "לענין", "שמחה", "דמחייבי"]
def marriage (free enslaved : Bool) := (free && !enslaved, enslaved && !free)
def duties (hear speak : Bool) := (hear && speak, hear || speak)
def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((context2bp2.drop 9).take 3 = ["(ישעיהו", "מה,", "יח)"]) else
  if p = «ravina-(i)» then decide ((context2bp7.drop 0).take 2 = ["אמר", "רבינא"]) else
  if p = «rava» then decide ((context2bp7.drop 2).take 2 = ["ואיתימא", "רבא"]) else
  false

theorem halfFree  :
    (inPassage «isaiah» = true ∧
     (words.drop 7).take 4 = ["לישא", "שפחה", "אינו", "יכול"] ∧
     (words.drop 27).take 5 = ["לא", "תהו", "בראה", "לשבת", "יצרה"]) ∧
    (((context2ap8.drop 0).take 4 = ["אמרו", "להם", "בית", "שמאי"]) ∧ (marriage true true = (false,false) ∧ marriage true false = (true,false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem speechOrHearing (h s : Bool) :
    ((words.drop 87).take 4 = ["שאינו", "שומע", "ואינו", "מדבר"] ∧
     (words.drop 113).take 5 = ["זה", "וזה", "הרי", "הן", "כפקחין"] ∧
     (words.drop 139).take 4 = ["וכאלם", "לא", "יפתח", "פיו"]) ∧
    ((duties h s).2 = false ↔ h = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem conflictingReports  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 155).take 2 = ["חייב:", "והתניא"]) ∧
    ((duties false true).1 ≠ (duties false true).2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem supportingList  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 179).take 3 = ["שפטורין", "מן", "הראייה"]) ∧
    (((context3ap1.drop 0).take 2 = ["חייב", "בשמחה"]) ∧ (duties true false = duties false true ∧ duties true false = (false,true) ∧ duties false false = (false,false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AppearanceAndRejoicing
