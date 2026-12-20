import VerifiedTalmud.Catalog
/-! 129b:9–11, 129b:13, 129b:17. Read each unresolved follow-up as leaving two alternatives for the other times, harm or neutrality. With no dependency specified every pair remains possible. These are readings of the text only. Keep Rabban Shimon ben Gamliel’s discussion of social practices separate. Compare Rabbi Yosei’s added permission with the narrower concession concerning twins, holding permission to tie fixed. Rav Naḥman reports through Rabba bar Avuha in Rav’s name the use of Ezekiel. Keep the five interpretive verbs in source order. Cutting occurs once, after the birth clause and before the three remaining interpretations. -/
namespace Talmud.OpenQuestionsAndFiveReadings
open Catalog

def paragraph9 : List String := ["המקיז", "דם", "שתייה", "לאלתר", "אכילה", "עד", "חצי", "מיל"]
def paragraph10 : List String := ["איבעיא", "להו", "שתייה", "לאלתר", "מעלי", "אבל", "בתר", "הכי", "קשי", "או", "דילמא", "לא", "קשי", "ולא", "מעלי", "תיקו"]
def paragraph11 : List String := ["איבעיא", "להו", "אכילה", "עד", "חצי", "מיל", "הוא", "דקמעלי", "הא", "בתר", "הכי", "ומקמי", "הכי", "קשי", "או", "דילמא", "לא", "קשי", "ולא", "מעלי", "תיקו"]
def paragraph13 : List String := ["וקושרין", "הטבור:", "ת\"ר", "קושרין", "הטבור", "ר'", "יוסי", "אומר", "אף", "חותכין", "וטומנין", "השליא", "כדי", "שיחם", "הולד", "אמר", "רשב\"ג", "בנות", "מלכים", "טומנות", "בספלים", "של", "שמן", "בנות", "עשירים", "בספוגים", "של", "צמר", "בנות", "עניים", "במוכין"]
def paragraph17 : List String := ["ומולדותיך", "ביום", "הולדת", "מכאן", "שמיילדים", "את", "הולד", "בשבת", "לא", "כרת", "שרך", "מכאן", "שחותכין", "הטבור", "בשבת", "ובמים", "לא", "רחצת", "למשעי", "מכאן", "שרוחצין", "הולד", "בשבת", "והמלח", "לא", "המלחת", "מכאן", "שמולחין", "הולד", "בשבת", "והחתל", "לא", "חתלת", "מכאן", "שמלפפין", "הולד", "בשבת:"]
def context129bp16 : List String := ["ואמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "כל", "האמור", "בפרשת", "תוכחה", "עושין", "לחיה", "בשבת", "שנאמר", "(יחזקאל", "טז,", "ד)", "ומולדותיך", "ביום", "הולדת", "אותך", "לא", "כרת", "שרך", "ובמים", "לא", "רחצת", "למשעי", "והמלח", "לא", "המלחת", "והחתל", "לא", "חתלת"]
def context129bp15 : List String := ["ואמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "מודים", "חכמים", "לר'", "יוסי", "בטבור", "של", "שני", "תינוקות", "שחותכין", "מ\"ט", "דמנתחי", "אהדדי"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph13 ++ paragraph17

def assessments : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]
def clauses := ["מיילדים","חותכין","רוחצין","מולחין","מלפפין"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 50).take 3 = ["ר'", "יוסי", "אומר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 60).take 2 = ["אמר", "רשב\"ג"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context129bp16.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((context129bp16.drop 4).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav» then decide ((context129bp16.drop 7).take 2 = ["אמר", "רב"]) else
  if p = «ezekiel» then decide ((context129bp16.drop 17).take 3 = ["(יחזקאל", "טז,", "ד)"]) else
  false

theorem twoUnresolvedQuestions :
    ((words.drop 2).take 6 = ["שתייה", "לאלתר", "אכילה", "עד", "חצי", "מיל"] ∧
     (words.drop 17).take 7 = ["או", "דילמא", "לא", "קשי", "ולא", "מעלי", "תיקו"] ∧
     (words.drop 38).take 7 = ["או", "דילמא", "לא", "קשי", "ולא", "מעלי", "תיקו"]) ∧
    (assessments.Nodup ∧ ∀ a b : Bool, (a,b) ∈ assessments) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro a b
  cases a <;> cases b <;> decide

theorem scopeOfConcession (twins : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context129bp15.drop 13).take 5 = ["בטבור", "של", "שני", "תינוקות", "שחותכין"] ∧
     (words.drop 50).take 5 = ["ר'", "יוסי", "אומר", "אף", "חותכין"] ∧
     (words.drop 60).take 4 = ["אמר", "רשב\"ג", "בנות", "מלכים"]) ∧
    ((true,true) ≠ (true,twins) ↔ twins = false) := by
  refine ⟨by decide, ?_⟩
  cases twins <;> decide

theorem orderedInterpretations :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 76).take 8 = ["ומולדותיך", "ביום", "הולדת", "מכאן", "שמיילדים", "את", "הולד", "בשבת"] ∧
     (words.drop 84).take 7 = ["לא", "כרת", "שרך", "מכאן", "שחותכין", "הטבור", "בשבת"] ∧
     (words.drop 91).take 4 = ["ובמים", "לא", "רחצת", "למשעי"] ∧
     (words.drop 99).take 3 = ["והמלח", "לא", "המלחת"] ∧
     (words.drop 106).take 3 = ["והחתל", "לא", "חתלת"]) ∧
    (clauses.Nodup ∧ clauses.length = 5 ∧ clauses.drop 1 = ["חותכין","רוחצין","מולחין","מלפפין"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OpenQuestionsAndFiveReadings
