import VerifiedTalmud.Catalog
/-! 34a:12–17. Fix theft and subsequent discovery of the thief. Compare requiring actual payment with accepting an undertaking to pay. The argument from contrasting formulations requires a common teaching as well as different words. Hold the observed difference fixed. -/
namespace Talmud.BorrowerPaymentAndThePairedTeachings
open Catalog

def paragraph12 : List String := ["תניא", "כוותיה", "דרב", "זביד", "השואל", "פרה", "מחבירו", "ונגנבה", "וקידם", "השואל", "ושילם", "ואח\"כ", "נמצא", "הגנב", "משלם", "תשלומי", "כפל", "לשואל"]
def paragraph13 : List String := ["ללישנא", "קמא", "דרב", "פפא", "ודאי", "לא", "הויא", "תיובתא", "ללישנא", "בתרא", "לימא", "תיהוי", "תיובתיה"]
def paragraph14 : List String := ["אמר", "לך", "רב", "פפא", "מי", "אלימא", "ממתניתין", "דקתני", "שילם", "ואוקימנא", "באמר", "הכא", "נמי", "באמר"]
def paragraph15 : List String := ["מי", "דמי", "התם", "לא", "קתני", "קידם", "הכא", "קתני", "קידם", "מאי", "קידם", "קידם", "ואמר"]
def paragraph16 : List String := ["הא", "מדקתני", "גבי", "שוכר", "ואמר", "וגבי", "שואל", "קידם", "ש\"מ", "דוקא", "קתני", "מידי", "גבי", "הדדי", "תניא"]
def paragraph17 : List String := ["שיילינהו", "לתנאי", "דבי", "רבי", "חייא", "ודבי", "ר'", "אושעיא", "ואמרי", "גבי", "הדדי", "תניין"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev earns (promiseEnough promised paid : Bool) := paid || (promiseEnough && promised)
abbrev contrast (together different : Bool) := together && different

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 2).take 2 = ["דרב", "זביד"]) else
  if p = «rav-pappa» then decide ((words.drop 31).take 4 = ["אמר", "לך", "רב", "פפא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 76).take 2 = ["רבי", "חייא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 78).take 3 = ["ודבי", "ר'", "אושעיא"]) else
  false

theorem textualCase (p a : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 8).take 3 = ["וקידם", "השואל", "ושילם"] ∧
     (words.drop 18).take 4 = ["ללישנא", "קמא", "דרב", "פפא"] ∧
     (words.drop 39).take 3 = ["שילם", "ואוקימנא", "באמר"]) ∧
    (earns true p a ≠ earns false p a ↔ p = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 60).take 6 = ["גבי", "שוכר", "ואמר", "וגבי", "שואל", "קידם"] ∧
     (words.drop 69).take 4 = ["מידי", "גבי", "הדדי", "תניא"] ∧
     (words.drop 81).take 4 = ["ואמרי", "גבי", "הדדי", "תניין"]) ∧
    (contrast t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BorrowerPaymentAndThePairedTeachings
