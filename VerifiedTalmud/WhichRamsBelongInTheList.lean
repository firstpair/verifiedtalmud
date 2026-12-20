import VerifiedTalmud.Catalog
/-! 24b:8, 24b:9–10, 24b:11. In Shmuel’s question to Avuah bar Ihi compare only availability for this owner’s atonement. Death and completed atonement both remove that purpose. The additional example is eaten in one day and lacks the bread, but it fails the procedural filter. Validity alone need not discharge the owner’s duty or put an offering on the list. Read through the objection about a sin offering share. Both Rabbi Yoḥanan’s rule and the initial broad reading of Reish Lakish allow the undivided case. The issue concerns extending that permission to specifically allocated funds. -/
namespace Talmud.WhichRamsBelongInTheList
open Catalog

def paragraph8 : List String := ["שלאחר", "כפרה", "סברא", "הוא", "שלאחר", "המיתה", "מאי", "טעם", "דלא", "חזיא", "לכפרה", "שלאחר", "כפרה", "נמי", "הא", "לא", "חזיא", "לכפרה"]
def paragraph9 : List String := ["ותו", "ליכא", "והאיכא", "ושאר", "כל", "שלמי", "נזיר", "ששחטן", "שלא", "כמצותן", "כשרים", "ולא", "עולין", "לבעלים", "לשום", "חובה", "ונאכלין", "ליום", "אחד", "ואינן", "טעונין", "לא", "לחם", "ולא", "זרוע"]
def paragraph10 : List String := ["כמצותן", "קא", "חשיב", "שלא", "כמצותן", "לא", "קא", "חשיב:"]
def paragraph11 : List String := ["היו", "לו", "מעות", "סתומים", "יפלו", "לנדבה:"]
def context24bp3 : List String := ["העולה", "תקרב", "עולה", "והשלמים", "תקרב", "כו':", "א\"ל", "שמואל", "לאבוה", "בר", "איהי", "לא", "תיתיב", "על", "כרעיך", "עד", "דאמרת", "לי", "הדא", "מילתא", "ואלו", "הן", "ארבעה", "אילים", "שאינן", "טעונין", "לחם", "שלו", "ושלה", "ושלאחר", "המיתה", "ושלאחר", "כפרה"]
def context24bp7 : List String := ["מת", "והיו", "לו", "מעות", "סתומים", "יפלו", "לנדבה", "מעות", "מפורשין", "דמי", "חטאת", "יוליך", "לים", "המלח", "לא", "נהנין", "ולא", "מועלין", "דמי", "עולה", "יביאו", "עולה", "ומועלין", "בהן", "דמי", "שלמים", "יביאו", "שלמים", "ונאכלין", "ליום", "אחד", "ואינן", "טעונין", "לחם"]
def context25ap1 : List String := ["והלא", "דמי", "חטאת", "מעורבין", "בהן", "א\"ר", "יוחנן", "הלכה", "היא", "בנזיר", "ר\"ל", "אמר", "(ויקרא", "כב,", "יח)", "לכל", "נדריהם", "ולכל", "נדבותם", "התורה", "אמרה", "מותר", "נדר", "יהא", "לנדבה"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11

def needsAtonement (alive fulfilled : Bool) := alive && !fulfilled
def listed (withoutBread properProcedure : Bool) := withoutBread && properProcedure
def donationEligible (explicitlyDivided : Bool) := !explicitlyDivided

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context24bp3.drop 7).take 1 = ["שמואל"]) else
  if p = «avuah-b-ihi» then decide ((context24bp3.drop 8).take 3 = ["לאבוה", "בר", "איהי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context25ap1.drop 6).take 4 = ["יוחנן", "הלכה", "היא", "בנזיר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context25ap1.drop 10).take 2 = ["ר\"ל", "אמר"]) else
  false

theorem parallel (doneAlready alive : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «avuah-b-ihi» = true ∧
     (context24bp7.drop 24).take 10 = ["דמי", "שלמים", "יביאו", "שלמים", "ונאכלין", "ליום", "אחד", "ואינן", "טעונין", "לחם"] ∧
     (words.drop 4).take 7 = ["שלאחר", "המיתה", "מאי", "טעם", "דלא", "חזיא", "לכפרה"] ∧
     (words.drop 11).take 7 = ["שלאחר", "כפרה", "נמי", "הא", "לא", "חזיא", "לכפרה"]) ∧
    (needsAtonement false doneAlready = needsAtonement alive true ∧ needsAtonement true false = true) := by
  refine ⟨by decide, ?_⟩
  cases doneAlready <;> cases alive <;> decide

theorem procedure (noBread p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (context24bp3.drop 22).take 5 = ["ארבעה", "אילים", "שאינן", "טעונין", "לחם"] ∧
     (words.drop 28).take 6 = ["כשרים", "ולא", "עולין", "לבעלים", "לשום", "חובה"] ∧
     (words.drop 46).take 5 = ["שלא", "כמצותן", "לא", "קא", "חשיב:"]) ∧
    (listed noBread false = false ∧ (listed true p = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases noBread <;> cases p <;> decide

theorem generalFunds (splitFunds : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 51).take 6 = ["היו", "לו", "מעות", "סתומים", "יפלו", "לנדבה:"]) ∧
    (donationEligible splitFunds ≠ true ↔ splitFunds = true) := by
  refine ⟨by decide, ?_⟩
  cases splitFunds <;> decide

end Talmud.WhichRamsBelongInTheList
