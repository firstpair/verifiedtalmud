import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 51a:10–11, 51a:12–13, 51a:16–17, 51a:20, 51a:21. The first proposal needs a stepdaughter already present and a daughter not yet present. Remarriage supplies a case with both present, removing that explanation. With acquisition fixed, the answer considers possible prior provision of funds. Model the effect of that concern on recovery from purchasers while keeping the two sources of support intact. Compare two proposed obstacles to collection from encumbered property, lack of documentation and lack of a fixed sum. A case lacking both cannot identify the operative test. Rabbi Yitzḥak’s case acknowledges both animals were found. Unlike the reply that one broke loose, a return of one leaves a positive proper part of the claim. For two this happens at just one whole number. Follow the challenge to Rabbi Yitzḥak into the teaching of Rabbi Eliezer ben Yaakov. Given an acknowledged part, whether the answer counts as a voluntary return changes the oath result. -/
namespace Talmud.DaughtersLiensAndTwoOxen
open Catalog

def paragraph10 : List String := ["מאי", "פסקא", "בת", "אשתו", "דהואי", "בשעת", "קנין", "מהני", "לה", "קנין", "בתו", "דלא", "הואי", "בשעת", "קנין", "לא", "מהני", "לה", "קנין"]
def paragraph11 : List String := ["מי", "לא", "עסקינן", "דהוו", "תרוייהו", "בשעת", "קנין", "והיכי", "דמי", "דגרשה", "ואהדרה"]
def paragraph12 : List String := ["אלא", "בתו", "דבתנאי", "בית", "דין", "קאכלה", "לא", "מהני", "לה", "קנין", "בת", "אשתו", "דלאו", "בתנאי", "בית", "דין", "קאכלה", "מהני", "לה", "קנין"]
def paragraph13 : List String := ["וכי", "מיגרע", "גרעה", "אלא", "בתו", "כיון", "דבתנאי", "בית", "דין", "קאכלה", "אימר", "צררי", "אתפסה"]
def paragraph16 : List String := ["תנאי", "היא", "דתניא", "אין", "מוציאין", "לאכילת", "פירות", "ולשבח", "קרקעות", "ולמזון", "אשה", "והבנות", "מנכסים", "משועבדים", "מפני", "תיקון", "העולם", "לפי", "שאין", "כתובין"]
def paragraph17 : List String := ["אמר", "ר'", "יוסי", "וכי", "מה", "תיקון", "העולם", "יש", "בזו", "והלא", "אין", "קצובין:"]
def paragraph20 : List String := ["שני", "שוורין", "קשורין", "מצאת", "והלה", "אומר", "מצאתי", "והחזרתי", "לך", "אחד", "מהן", "הרי", "זה", "נשבע"]
def paragraph21 : List String := ["ור'", "יצחק", "לית", "ליה", "המוצא", "מציאה", "לא", "ישבע", "מפני", "תיקון", "העולם"]
def context51bp1 : List String := ["הוא", "דאמר", "כרבי", "אליעזר", "בן", "יעקב", "דתניא", "ר'", "אליעזר", "בן", "יעקב", "אומר", "פעמים", "שאדם", "נשבע", "על", "טענת", "עצמו", "כיצד", "מנה", "לאביך", "בידי", "והאכלתיו", "פרס", "הרי", "זה", "נשבע", "וזה", "הוא", "שנשבע", "על", "טענת", "עצמו"]
def context51ap9 : List String := ["אי", "הכי", "בנות", "נמי", "בשקנו", "לזו", "ולא", "קנו", "לזו"]
def context51ap19 : List String := ["מ\"ט", "שוורין", "מנתחי", "מהדדי", "כיסין", "לא", "מנתחי", "מהדדי"]
def context51bp2 : List String := ["וחכ\"א", "אינו", "אלא", "כמשיב", "אבידה", "ופטור"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph16 ++ paragraph17 ++ paragraph20 ++ paragraph21

def timing (stepPresent otherPresent : Bool) := stepPresent && !otherPresent
def canCollect (acquired priorProvision : Bool) := acquired && !priorProvision
def lien (writtenRule recorded fixed : Bool) := if writtenRule then recorded else fixed
def oath (voluntary partialDebt : Bool) := partialDebt && !voluntary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 85).take 2 = ["יוסי", "וכי"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 110).take 3 = ["יצחק", "לית", "ליה"]) else
  if p = «eliezer-ben-yaakov-oath» then decide ((context51bp1.drop 2).take 4 = ["כרבי", "אליעזר", "בן", "יעקב"]) else
  false

theorem remarriage (d : Bool) :
    ((context51ap9.drop 4).take 5 = ["בשקנו", "לזו", "ולא", "קנו", "לזו"] ∧
     (words.drop 10).take 5 = ["בתו", "דלא", "הואי", "בשעת", "קנין"] ∧
     (words.drop 22).take 8 = ["דהוו", "תרוייהו", "בשעת", "קנין", "והיכי", "דמי", "דגרשה", "ואהדרה"]) ∧
    (timing true d = !d ∧ timing true true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem provision (p : Bool) :
    ((words.drop 31).take 5 = ["בתו", "דבתנאי", "בית", "דין", "קאכלה"] ∧
     (words.drop 50).take 3 = ["וכי", "מיגרע", "גרעה"] ∧
     (words.drop 60).take 3 = ["אימר", "צררי", "אתפסה"]) ∧
    (canCollect true p ≠ canCollect true false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem notice (w f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 75).take 8 = ["מנכסים", "משועבדים", "מפני", "תיקון", "העולם", "לפי", "שאין", "כתובין"] ∧
     (words.drop 92).take 3 = ["והלא", "אין", "קצובין:"]) ∧
    (lien true w f ≠ lien false w f ↔ w ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases f <;> decide

theorem admission (returned : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (context51ap19.drop 1).take 3 = ["שוורין", "מנתחי", "מהדדי"] ∧
     (words.drop 95).take 4 = ["שני", "שוורין", "קשורין", "מצאת"] ∧
     (words.drop 101).take 8 = ["מצאתי", "והחזרתי", "לך", "אחד", "מהן", "הרי", "זה", "נשבע"]) ∧
    ((0 < 2 - returned ∧ 2 - returned < 2) ↔ returned = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem challenge (v : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «eliezer-ben-yaakov-oath» = true ∧
     (context51bp2.drop 3).take 3 = ["כמשיב", "אבידה", "ופטור"] ∧
     (words.drop 113).take 7 = ["המוצא", "מציאה", "לא", "ישבע", "מפני", "תיקון", "העולם"]) ∧
    ((oath v true = true ↔ v = false) ∧ oath v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.DaughtersLiensAndTwoOxen
