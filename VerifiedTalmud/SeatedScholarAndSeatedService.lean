import VerifiedTalmud.Catalog
/-! 16a:11, 16a:12, 16a:13. In Rav Mesharshiyya’s argument about the non-priest, allow the seated scholar to testify but retain the standing requirement for Temple service. Compare applying the ordinary rule to the entire category with applying the scholar’s exception. The passage offers a second line of inference if the category objection is retained. Limit the comparison to posture. Standing answers both tests while sitting distinguishes the two locations. -/
namespace Talmud.SeatedScholarAndSeatedService
open Catalog

def paragraph11 : List String := ["מה", "ליושב", "שכן", "פסול", "לעדות", "מיושב", "ת\"ח"]
def paragraph12 : List String := ["מה", "לשם", "יושב", "שכן", "פסול", "לעדות", "שם", "יושב", "לא", "פריך", "ואם", "ת\"ל", "פריך", "אתיא", "מיושב", "ומחדא", "מהנך"]
def paragraph13 : List String := ["ויושב", "דכשר", "בבמה", "מנלן", "אמר", "קרא", "(דברים", "י,", "ח)", "לעמוד", "לפני", "ה'", "לשרתו", "לפני", "ה'", "ולא", "לפני", "במה:"]
def context16ap10 : List String := ["רב", "משרשיא", "אמר", "אתיא", "ק\"ו", "מיושב", "מה", "יושב", "שאוכל", "אם", "עבד", "חילל", "זר", "שאינו", "אוכל", "אינו", "דין", "שאם", "עבד", "חילל"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph13

def testimony (seated scholar : Bool) := !seated || scholar
def service (seated temple : Bool) := !seated || !temple

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((context16ap10.drop 0).take 2 = ["רב", "משרשיא"]) else
  false

theorem scholarsException (s h : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (context16ap10.drop 12).take 3 = ["זר", "שאינו", "אוכל"] ∧
     (words.drop 2).take 5 = ["שכן", "פסול", "לעדות", "מיושב", "ת\"ח"]) ∧
    (testimony s h ≠ service s true ↔ s = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem categoryOrInstance (s h : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 13).take 4 = ["שם", "יושב", "לא", "פריך"] ∧
     (words.drop 20).take 4 = ["אתיא", "מיושב", "ומחדא", "מהנך"]) ∧
    (testimony s h ≠ testimony s false ↔ s = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem privateAltar (s : Bool) :
    ((words.drop 33).take 2 = ["לעמוד", "לפני"] ∧
     (words.drop 39).take 3 = ["ולא", "לפני", "במה:"]) ∧
    (service s true ≠ service s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SeatedScholarAndSeatedService
