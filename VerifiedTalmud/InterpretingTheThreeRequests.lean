import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.PetachiahIsMordekhai
/-! 64b:2–4, 64b:6–7, 64b:8, 64b:9, 64b:10–12. The preference for nearby grain is explained by freshness or by taking the first opportunity. Its failure to ripen permits looking farther afield. Follow this account of Hyrcanus outside and Aristobulus inside. Record the substitution in the basket and the association of both unusual grain sources with the crisis. Model Mordekhai’s two word orders, with the attested barley source first. Repeat the search with the eye and barrier signs and compare the first candidate with the mishnah. Count sin offerings first and burnt offerings second. Three voluntary pairs preserve the six birds while changing all three initial sin offerings. The continuation identifies Petaḥya with Mordekhai in this account. -/
namespace Talmud.InterpretingTheThreeRequests
open Catalog

def paragraph2 : List String := ["מתני׳", "מצות", "העומר", "להביא", "מן", "הקרוב", "לא", "ביכר", "הקרוב", "לירושלים", "מביאין", "אותו", "מכל", "מקום", "מעשה", "שבא", "העומר", "מגגות", "צריפין", "ושתי", "הלחם", "מבקעת", "עין", "סוכר:"]
def paragraph3 : List String := ["גמ׳", "מאי", "טעמא", "איבעית", "אימא", "משום", "כרמל"]
def paragraph4 : List String := ["ואיבעית", "אימא", "משום", "דאין", "מעבירין", "על", "המצות:"]
def paragraph6 : List String := ["היה", "שם", "זקן", "אחד", "שהיה", "מכיר", "בחכמת", "יוונית", "לעז", "להם", "בחכמת", "יוונית", "אמר", "להן", "כל", "זמן", "שעסוקין", "בעבודה", "אין", "נמסרין", "בידכם", "למחר", "שלשלו", "להן", "דינרין", "בקופה", "והעלו", "להן", "חזיר", "כיון", "שהגיע", "לחצי", "חומה", "נעץ", "צפרניו", "בחומה", "ונזדעזעה", "ארץ", "ישראל", "ארבע", "מאות", "פרסה", "על", "ארבע", "מאות", "פרסה"]
def paragraph7 : List String := ["באותה", "שעה", "אמרו", "ארור", "שיגדל", "חזיר", "וארור", "שילמד", "בנו", "חכמת", "יוונית", "ועל", "אותה", "שעה", "שנינו", "מעשה", "שבא", "עומר", "מגגות", "צריפין", "ושתי", "הלחם", "מבקעת", "עין", "סוכר"]
def paragraph8 : List String := ["כי", "מטא", "עומר", "לא", "הוו", "ידעי", "מהיכא", "אייתי", "עומר", "אכרזו", "אתא", "ההוא", "חרשא", "אותיב", "חדא", "ידא", "אאיגרא", "וחדא", "ידיה", "אצריפא", "אמר", "להו", "מרדכי", "מי", "איכא", "דוכתא", "דשמה", "גגות", "צריפין", "או", "צריפין", "גגות", "בדקו", "ואשכחוה"]
def paragraph9 : List String := ["כי", "בעי", "לאתוי", "שתי", "הלחם", "לא", "הוו", "ידעי", "מהיכא", "לאתויי", "אכרזו", "אתא", "ההוא", "גברא", "חרשא", "אותיב", "ידיה", "אעיניה", "וחדא", "ידא", "אסיכרא", "אמר", "להו", "מרדכי", "ומי", "איכא", "דוכתא", "דשמה", "עין", "סוכר", "או", "סוכר", "עין", "בדקו", "ואשכחו"]
def paragraph10 : List String := ["הנהו", "שלש", "נשים", "דאייתו", "שלש", "קינין", "חדא", "אמרה", "לזיבתי", "וחדא", "אמרה", "לימתי", "וחדא", "אמרה", "לעונתי"]
def paragraph11 : List String := ["סבור", "מינה", "זיבתי", "זבה", "ממש", "לימתי", "לימתי", "ממש", "לעונתי", "לעונתה", "דכולהו", "חדא", "חטאת", "וחדא", "עולה"]
def paragraph12 : List String := ["אמר", "להו", "מרדכי", "שמא", "בזוב", "סיכנה", "שמא", "בים", "סיכנה", "שמא", "בעינה", "סיכנה", "דכולהו", "עולות", "נינהו", "בדוק", "ואשכח"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
def context64bp5 : List String := ["מעשה", "שבא", "[העומר]", "מגגות", "צריפין:", "תנו", "רבנן", "כשצרו", "מלכי", "בית", "חשמונאי", "זה", "על", "זה", "והיה", "הורקנוס", "מבחוץ", "ואריסטובלוס", "מבפנים", "בכל", "יום", "ויום", "היו", "משלשלין", "להן", "דינרין", "בקופה", "ומעלין", "להן", "תמידין"]
def context64bp8 : List String := ["כי", "מטא", "עומר", "לא", "הוו", "ידעי", "מהיכא", "אייתי", "עומר", "אכרזו", "אתא", "ההוא", "חרשא", "אותיב", "חדא", "ידא", "אאיגרא", "וחדא", "ידיה", "אצריפא", "אמר", "להו", "מרדכי", "מי", "איכא", "דוכתא", "דשמה", "גגות", "צריפין", "או", "צריפין", "גגות", "בדקו", "ואשכחוה"]
def context65ap1 : List String := ["והיינו", "דתנן", "פתחיה", "על", "הקינין", "זה", "מרדכי", "למה", "נקרא", "שמו", "פתחיה", "פותח", "דברים", "ודורשן", "ויודע", "בשבעים", "לשון"]
def sites (a b : String) := [(a,b),(b,a)]
def nearField (ripe : Bool) := if ripe then "near" else "anywhere"
def nests (voluntary : Bool) (women : Nat) := if voluntary then (0,2*women) else (women,women)
def inPassage (p : Person) : Bool :=
  if p = «hyrcanus-the-hasmonean» then decide ((context64bp5.drop 14).take 3 = ["והיה", "הורקנוס", "מבחוץ"]) else
  if p = «aristobulus» then decide ((context64bp5.drop 17).take 2 = ["ואריסטובלוס", "מבפנים"]) else
  if p = «mordekhai» then decide ((context64bp8.drop 20).take 3 = ["אמר", "להו", "מרדכי"]) else
  if p = «petachiah» then decide ((context65ap1.drop 2).take 5 = ["פתחיה", "על", "הקינין", "זה", "מרדכי"]) else
  false

theorem nearby  :
    ((words.drop 1).take 5 = ["מצות", "העומר", "להביא", "מן", "הקרוב"] ∧
     (words.drop 6).take 4 = ["לא", "ביכר", "הקרוב", "לירושלים"] ∧
     (words.drop 29).take 2 = ["משום", "כרמל"] ∧
     (words.drop 33).take 5 = ["משום", "דאין", "מעבירין", "על", "המצות:"]) ∧
    (nearField true = "near" ∧ nearField false = "anywhere") := by
  refine ⟨by decide, ?_⟩
  decide

theorem siege  :
    (inPassage «hyrcanus-the-hasmonean» = true ∧
     inPassage «aristobulus» = true ∧
     (words.drop 64).take 3 = ["והעלו", "להן", "חזיר"] ∧
     (words.drop 87).take 3 = ["ארור", "שיגדל", "חזיר"] ∧
     (words.drop 95).take 4 = ["ועל", "אותה", "שעה", "שנינו"]) ∧
    ([("omer","גגות צריפין"),("two loaves","עין סוכר")].map Prod.snd = ["גגות צריפין","עין סוכר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem roof  :
    (inPassage «mordekhai» = true ∧
     (words.drop 122).take 4 = ["אותיב", "חדא", "ידא", "אאיגרא"] ∧
     (words.drop 136).take 5 = ["גגות", "צריפין", "או", "צריפין", "גגות"] ∧
     (words.drop 141).take 2 = ["בדקו", "ואשכחוה"]) ∧
    (sites "גגות" "צריפין" = [("גגות","צריפין"),("צריפין","גגות")]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem eye  :
    (inPassage «mordekhai» = true ∧
     (words.drop 158).take 3 = ["אותיב", "ידיה", "אעיניה"] ∧
     (words.drop 171).take 5 = ["עין", "סוכר", "או", "סוכר", "עין"] ∧
     (words.drop 176).take 2 = ["בדקו", "ואשכחו"]) ∧
    ((sites "עין" "סוכר").head? = some ("עין","סוכר")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem offerings  :
    (inPassage «mordekhai» = true ∧
     inPassage «petachiah» = true ∧
     (words.drop 179).take 5 = ["שלש", "נשים", "דאייתו", "שלש", "קינין"] ∧
     (words.drop 203).take 5 = ["דכולהו", "חדא", "חטאת", "וחדא", "עולה"] ∧
     (words.drop 220).take 5 = ["דכולהו", "עולות", "נינהו", "בדוק", "ואשכח"]) ∧
    (nests false 3 = (3,3) ∧ nests true 3 = (0,6) ∧ PetachiahIsMordekhai.inPassage «petachiah» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InterpretingTheThreeRequests
