import VerifiedTalmud.Catalog
/-! 114a:13, 114a:14, 114a:24. For otherwise unfinished hides, record susceptibility to impurity from designating them for use. Keep actual contact with a source of impurity outside this test. Distinguish ordinary professional preparation for sale from household designation. Only an affirmative designation exposes the contrast. The following case of disputed ownership is a separate test. Ulla can use known despair. For Rabba’s answer following Rabbi Shimon, an armed band and the customs collectors are distinct examples within the same robbery category. -/
namespace Talmud.HidesAndTheTwoRobbers
open Catalog

def paragraph13 : List String := ["תנן", "התם", "עורות", "של", "בעל", "הבית", "מחשבה", "מטמאתן"]
def paragraph14 : List String := ["ושל", "עבדן", "אין", "מחשבה", "מטמאתן"]
def paragraph24 : List String := ["אי", "הכי", "היינו", "גזלן", "תרי", "גווני", "גזלן"]
def context114ap22 : List String := ["בשלמא", "לעולא", "דאמר", "בידוע", "קני", "הכא", "נמי", "בידוע", "ודברי", "הכל"]
def context114ap23 : List String := ["אלא", "לרבה", "דאמר", "בידוע", "נמי", "מחלוקת", "הא", "מני", "לא", "רבנן", "ולא", "ר\"ש", "בלסטים", "מזויין", "ור\"ש", "היא"]
def context114ap15 : List String := ["של", "גזלן", "אין", "מחשבה", "מטמאתן", "ושל", "גנב", "מחשבה", "מטמאתן"]
def context114ap5 : List String := ["מתני׳", "נטלו", "מוכסין", "את", "חמורו", "ונתנו", "לו", "חמור", "אחר", "נטלו", "לסטים", "את", "כסותו", "ונתנו", "לו", "כסות", "אחרת", "הרי", "אלו", "שלו", "מפני", "שהבעלים", "מתייאשין", "מהן:", "המציל", "מן", "הנהר", "או", "מן", "הגייס", "או", "מן", "הלסטין", "אם", "נתייאשו", "הבעלים", "הרי", "אלו", "שלו", "וכן", "נחיל", "של", "דבורים", "אם", "נתייאשו", "הרי", "אלו", "שלו"]
def words : List String := paragraph13 ++ paragraph14 ++ paragraph24

def susceptible (professional intended : Bool) := intended && !professional
def robberType (collector armedBand : Bool) := collector || armedBand

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context114ap22.drop 1).take 1 = ["לעולא"]) else
  if p = «rabbah-b-nachmani» then decide ((context114ap23.drop 1).take 1 = ["לרבה"]) else
  if p = «shimon-bar-yochai» then decide ((context114ap23.drop 14).take 2 = ["ור\"ש", "היא"]) else
  false

theorem household (intends : Bool) :
    ((words.drop 2).take 6 = ["עורות", "של", "בעל", "הבית", "מחשבה", "מטמאתן"]) ∧
    (susceptible false intends = intends ∧ susceptible false true = true) := by
  refine ⟨by decide, ?_⟩
  cases intends <;> decide

theorem craft (intends : Bool) :
    ((context114ap15.drop 0).take 5 = ["של", "גזלן", "אין", "מחשבה", "מטמאתן"] ∧
     (words.drop 8).take 5 = ["ושל", "עבדן", "אין", "מחשבה", "מטמאתן"]) ∧
    ((susceptible true intends ≠ susceptible false intends ↔ intends = true) ∧ susceptible true intends = false) := by
  refine ⟨by decide, ?_⟩
  cases intends <;> decide

theorem twoKinds :
    (inPassage «ulla» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context114ap5.drop 1).take 4 = ["נטלו", "מוכסין", "את", "חמורו"] ∧
     (context114ap23.drop 12).take 2 = ["בלסטים", "מזויין"] ∧
     (words.drop 13).take 7 = ["אי", "הכי", "היינו", "גזלן", "תרי", "גווני", "גזלן"]) ∧
    (robberType true false = true ∧ robberType false true = true ∧ (true,false) ≠ (false,true) ∧ robberType false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HidesAndTheTwoRobbers
