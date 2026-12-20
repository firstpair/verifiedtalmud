import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 98a:9, 98a:10. Rabba son of Rava asks Rav Yosef. Take an otherwise proper sale, setting aside the objection to self-appraisal illustrated by Rabbi Ammi. Lack of announcement alone does not defeat it, while announcement cannot substitute for the oath. For the two specified sales use the larger of price received and value removed from the estate. The gain counts for the estate and a loss cannot be shifted to it. The unpaid balance vanishes exactly when one quantity reaches the claim. -/
namespace Talmud.TheWidowsSaleAndItsCredit
open Catalog

def paragraph9 : List String := ["והלכתא", "צריכה", "שבועה", "ואינה", "צריכה", "הכרזה:"]
def paragraph10 : List String := ["מתני׳", "אלמנה", "שהיתה", "כתובתה", "מאתים", "ומכרה", "שוה", "מנה", "במאתים", "או", "שוה", "מאתים", "במנה", "נתקבלה", "כתובתה"]
def context98ap3 : List String := ["שלח", "ליה", "רבה", "בריה", "דרבא", "לרב", "יוסף", "מוכרת", "שלא", "בב\"ד", "צריכה", "שבועה", "או", "אין", "צריכה", "שבועה", "ותבעי", "לך", "הכרזה"]
def context98ap8 : List String := ["אתא", "לקמיה", "דרבי", "אמי", "אמר", "ליה", "מאן", "שם", "לך"]
def words : List String := paragraph9 ++ paragraph10

def cleared (swore _announced : Bool) := swore
def outstanding (claim value price : Nat) := claim - max value price

def inPassage (p : Person) : Bool :=
  if p = «rabba-son-of-rava» then decide ((context98ap3.drop 2).take 3 = ["רבה", "בריה", "דרבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context98ap3.drop 5).take 2 = ["לרב", "יוסף"]) else
  if p = «rabbi-ammi» then decide ((context98ap8.drop 2).take 2 = ["דרבי", "אמי"]) else
  false

theorem twoSafeguards (s : Bool) :
    (inPassage «rabba-son-of-rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (context98ap3.drop 7).take 9 = ["מוכרת", "שלא", "בב\"ד", "צריכה", "שבועה", "או", "אין", "צריכה", "שבועה"] ∧
     (words.drop 1).take 5 = ["צריכה", "שבועה", "ואינה", "צריכה", "הכרזה:"]) ∧
    (cleared s false = cleared s true ∧ cleared false true = false ∧ cleared true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem satisfaction (c v p : Nat) :
    ((words.drop 11).take 10 = ["ומכרה", "שוה", "מנה", "במאתים", "או", "שוה", "מאתים", "במנה", "נתקבלה", "כתובתה"]) ∧
    (outstanding 200 100 200 = 0 ∧ outstanding 200 200 100 = 0 ∧ (outstanding c v p = 0 ↔ c ≤ v ∨ c ≤ p)) := by
  refine ⟨by decide, ?_⟩
  unfold outstanding
  omega

end Talmud.TheWidowsSaleAndItsCredit
