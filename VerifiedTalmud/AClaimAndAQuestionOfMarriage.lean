import VerifiedTalmud.Catalog
import VerifiedTalmud.DifferentEffectsOfExclusion
/-! 25b:1, 25b:4. Compare Beit Shammai and Beit Hillel where the husband has died before the test and the widow lacks independent proof. If the note counts as collected the heirs must rebut her claim. An objection to Rav Naḥman’s report from Rabba bar Avuha begins by listing other exclusions. Reuse the earlier outcome model. Incomplete union and a distinct disqualification each suffice without implying the other. -/
namespace Talmud.AClaimAndAQuestionOfMarriage
open Catalog

def paragraph1 : List String := ["וב\"ה", "סברי", "שטר", "העומד", "לגבות", "לאו", "כגבוי", "דמי"]
def paragraph4 : List String := ["מיתיבי", "המקנא", "לארוסתו", "ולשומרת", "יבם", "שלו", "אם", "עד", "שלא", "כנסה", "נסתרה", "לא", "שותה", "ולא", "נוטלת", "כתובתה"]
def context25ap22 : List String := ["מתו", "בעליהן", "עד", "שלא", "שתו", "ב\"ש", "כו'", "במאי", "קמיפלגי", "בית", "שמאי", "סברי", "שטר", "העומד", "לגבות", "כגבוי", "דמי"]
def context25bp2 : List String := ["מעוברת", "חבירו", "כו'", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "מחלוקת", "בעקרה", "וזקינה"]
def context25bp3 : List String := ["אבל", "איילונית", "דברי", "הכל", "לא", "שותה", "ולא", "נוטלת", "כתובתה", "שנאמר", "(במדבר", "ה,", "כח)", "ונקתה", "ונזרעה", "זרע", "מי", "שדרכה", "להזריע", "יצאה", "זו", "שאין", "דרכה", "להזריע"]
def context26ap1 : List String := ["מעוברת", "חבירו", "ומינקת", "חבירו", "לא", "שותות", "ולא", "נוטלות", "כתובה", "דברי", "ר'", "מאיר"]
def words : List String := paragraph1 ++ paragraph4

open DifferentEffectsOfExclusion
def collects (asPaid proofAgainst : Bool) := asPaid && !proofAgainst

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((context25ap22.drop 9).take 3 = ["בית", "שמאי", "סברי"]) else
  if p = «hillel» then decide ((words.drop 0).take 2 = ["וב\"ה", "סברי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context25bp2.drop 3).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((context25bp2.drop 6).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  false

theorem burdenOfProof (against : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 2).take 6 = ["שטר", "העומד", "לגבות", "לאו", "כגבוי", "דמי"]) ∧
    (collects true against ≠ collects false against ↔ against = false) := by
  refine ⟨by decide, ?_⟩
  cases against <;> decide

theorem beforeEntry (a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (context25bp3.drop 0).take 9 = ["אבל", "איילונית", "דברי", "הכל", "לא", "שותה", "ולא", "נוטלת", "כתובתה"] ∧
     (context26ap1.drop 0).take 9 = ["מעוברת", "חבירו", "ומינקת", "חבירו", "לא", "שותות", "ולא", "נוטלות", "כתובה"] ∧
     (words.drop 14).take 10 = ["אם", "עד", "שלא", "כנסה", "נסתרה", "לא", "שותה", "ולא", "נוטלת", "כתובתה"]) ∧
    (outcome a b false = (false,false) ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AClaimAndAQuestionOfMarriage
