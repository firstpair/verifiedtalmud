import VerifiedTalmud.Catalog
/-! 49a:8, 49a:20. Model the textual distinction between an ordinary drink and the additional act in Rabbi Yehoshua ben Levi’s report about Rabbi Ḥanina. Use only the conditions in the passage’s reconstruction of the question. The transfer back into the hands establishes a second scoop. In that branch Rav Pappa points to the new act and Rav Huna son of Rav Yehoshua objects to the amount. An additional fit requirement matters exactly on a mismatch. -/
namespace Talmud.TwoQuestionsAndASecondScoop
open Catalog

def paragraph8 : List String := ["לשתות", "פשיטא", "דתנן", "כל", "האוכלין", "אוכל", "אדם", "לרפואה", "וכל", "המשקין", "שותה"]
def paragraph20 : List String := ["תא", "שמע"]
def context49ap7 : List String := ["למימרא", "דרבי", "יהושע", "בן", "לוי", "קשיש", "והאמר", "רבי", "יהושע", "בן", "לוי", "לי", "התיר", "רבי", "חנינא", "לשתות", "שחליים", "בשבת"]
def context49ap16 : List String := ["מאי", "הוי", "עלה", "אמר", "רב", "פפא", "אי", "חופן", "חוזר", "וחופן", "חבירו", "נכנס", "בחפינתו", "דהא", "מקיימא", "חפינה", "אי", "אין", "חופן", "וחוזר", "וחופן", "תבעי", "לך"]
def context49ap17 : List String := ["אמר", "ליה", "רב", "הונא", "בריה", "דרב", "יהושע", "לרב", "פפא", "אדרבה", "אי", "חופן", "וחוזר", "וחופן", "לא", "יכנס", "אחר", "בחפינתו", "אי", "אפשר", "שלא", "יחסר", "ושלא", "יותיר", "ואי", "אין", "חופן", "חוזר", "וחופן", "תיבעי", "לך"]
def context49ap9 : List String := ["אלא", "לשחוק", "ולשתות", "שחליים", "בשבת", "היכי", "דמי", "אי", "דאיכא", "סכנתא", "משרא", "שרי", "ואי", "דליכא", "סכנתא", "מיסר", "אסיר", "לעולם", "דאיכא", "סכנתא", "והכי", "קא", "מבעיא", "ליה", "מי", "מסיא", "דניחול", "עלייהו", "שבתא", "או", "לא", "מסיא", "ולא", "ניחול", "עלייהו", "שבתא"]
def context49bp1 : List String := ["כיצד", "הוא", "עושה", "אוחז", "את", "הבזך", "בראש", "אצבעותיו", "ויש", "אומרים", "בשיניו", "ומעלה", "בגודלו", "עד", "שמגעת", "לבין", "אצילי", "ידיו", "וחוזר", "ומחזירה", "לתוך", "חפניו", "וצוברה", "כדי", "שיהא", "עשנה", "שוהה", "לבוא", "ויש", "אומרים", "מפזרה", "כדי", "שיהא", "עשנה", "ממהרת", "לבוא"]
def context49bp2 : List String := ["וזו", "היא", "עבודה", "קשה", "שבמקדש", "זו", "היא", "ותו", "לא", "והא", "איכא", "מליקה", "והא", "איכא", "קמיצה", "אלא", "זו", "היא", "עבודה", "קשה", "מעבודות", "קשות", "שבמקדש", "שמע", "מינה", "חופן", "וחוזר", "וחופן", "שמע", "מינה"]
def words : List String := paragraph8 ++ paragraph20

def drinkReading (grind danger useful : Bool) := !grind || (danger && useful)
def successor (another exact : Bool) := another && exact

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((context49ap7.drop 7).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((context49ap7.drop 13).take 2 = ["רבי", "חנינא"]) else
  if p = «rav-pappa» then decide ((context49ap16.drop 4).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((context49ap17.drop 2).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem extraAction (g d : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (context49ap9.drop 0).take 3 = ["אלא", "לשחוק", "ולשתות"] ∧
     (words.drop 3).take 8 = ["כל", "האוכלין", "אוכל", "אדם", "לרפואה", "וכל", "המשקין", "שותה"]) ∧
    (drinkReading g d true ≠ drinkReading g d false ↔ g = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> decide

theorem whatTheBaraitaSettles (fits : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (context49bp1.drop 18).take 4 = ["וחוזר", "ומחזירה", "לתוך", "חפניו"] ∧
     (context49bp2.drop 23).take 5 = ["שמע", "מינה", "חופן", "וחוזר", "וחופן"] ∧
     (words.drop 11).take 2 = ["תא", "שמע"]) ∧
    (successor true true ≠ successor true fits ↔ fits = false) := by
  refine ⟨by decide, ?_⟩
  cases fits <;> decide

end Talmud.TwoQuestionsAndASecondScoop
