import VerifiedTalmud.Catalog
/-! 18a:14. Extending the ordinary use of “living” to include the righteous changes that designation exactly in the case of a righteous person who has died. Under this inclusive reading a righteous person retains the designation across death. For someone outside that category the same inference is unavailable. -/
namespace Talmud.BenaiahAndTheTwoSensesOfLife
open Catalog

def words : List String := ["אמר", "ליה", "ומי", "ידעי", "כולי", "האי", "והא", "כתיב", "(קהלת", "ט,", "ה)", "והמתים", "אינם", "יודעים", "מאומה", "אמר", "ליה", "אם", "קרית", "לא", "שנית", "אם", "שנית", "לא", "שלשת", "אם", "שלשת", "לא", "פירשו", "לך", "(קהלת", "ט,", "ה)", "כי", "החיים", "יודעים", "שימותו", "אלו", "צדיקים", "שבמיתתן", "נקראו", "חיים", "שנאמר", "(שמואל", "ב", "כג,", "כ)", "ובניהו", "בן", "יהוידע", "בן", "איש", "חי", "רב", "פעלים", "מקבצאל", "הוא", "הכה", "את", "שני", "אריאל", "מואב", "והוא", "ירד", "והכה", "את", "הארי", "בתוך", "הבור", "ביום", "השלג"]

def calledLiving (alive righteous : Bool) := alive || righteous

def inPassage (p : Person) : Bool :=
  if p = «beniyahu» then decide ((words.drop 47).take 1 = ["ובניהו"]) else
  if p = «yehoyada» then decide ((words.drop 49).take 1 = ["יהוידע"]) else
  false

theorem textualCase (a r : Bool) :
    (inPassage «beniyahu» = true ∧
     inPassage «yehoyada» = true ∧
     (words.drop 37).take 5 = ["אלו", "צדיקים", "שבמיתתן", "נקראו", "חיים"] ∧
     (words.drop 47).take 6 = ["ובניהו", "בן", "יהוידע", "בן", "איש", "חי"]) ∧
    (calledLiving a r ≠ a ↔ a = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «beniyahu» = true ∧
     inPassage «yehoyada» = true ∧
     (words.drop 33).take 9 = ["כי", "החיים", "יודעים", "שימותו", "אלו", "צדיקים", "שבמיתתן", "נקראו", "חיים"]) ∧
    (calledLiving true r = calledLiving false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BenaiahAndTheTwoSensesOfLife
