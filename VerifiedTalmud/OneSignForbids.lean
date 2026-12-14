import VerifiedTalmud.Catalog
/-! 54a:10–12. Take two signs as a complete slaughter. Rav Huna’s case has one sign cut. A true flag marks a source case involving beings with understanding. The objection is that an animal differs. -/
namespace Talmud.OneSignForbids
open Catalog

def paragraph10 : List String := ["אמר", "להו", "רב", "נחמן", "פוקו", "ואמרו", "ליה", "לעולא", "כבר", "תרגמה", "רב", "הונא", "לשמעתיך", "בבבל", "דאמר", "רב", "הונא", "היתה", "בהמת", "חבירו", "רבוצה", "בפני", "עבודת", "כוכבים", "כיון", "ששחט", "בה", "סימן", "אחד", "אסרה"]
def paragraph11 : List String := ["מנא", "לן", "דאסרה", "אילימא", "מכהנים", "ודלמא", "שאני", "כהנים", "דבני", "דעה", "נינהו"]
def paragraph12 : List String := ["ואלא", "מאבני", "מזבח", "ודלמא", "כדר\"פ"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev inferable (understanding : Bool) := !understanding

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 1 = ["נחמן"]) else
  if p = «ulla» then decide ((words.drop 7).take 1 = ["לעולא"]) else
  if p = «rav-huna» then decide ((words.drop 11).take 1 = ["הונא"]) else
  false

theorem textualCase (signs cut : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 24).take 6 = ["כיון", "ששחט", "בה", "סימן", "אחד", "אסרה"]) ∧
    (signs = 2 → cut = 1 → cut < signs) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (u : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 35).take 6 = ["ודלמא", "שאני", "כהנים", "דבני", "דעה", "נינהו"]) ∧
    (inferable u = false ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.OneSignForbids
