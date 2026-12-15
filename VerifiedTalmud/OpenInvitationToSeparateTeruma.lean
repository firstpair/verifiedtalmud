import VerifiedTalmud.Catalog
/-! 36b:1–4. Require authorization but exclude personal appointment under the vow against benefit. Rava’s example uses the owner’s produce with general consent. Vary the disputed requirement for a donor using the donor’s produce. -/
namespace Talmud.OpenInvitationToSeparateTeruma
open Catalog

def paragraph1 : List String := ["איבעיא", "להו", "התורם", "משלו", "על", "של", "חבירו", "צריך", "דעתו", "או", "לא", "מי", "אמרינן", "כיון", "דזכות", "הוא", "לו", "לא", "צריך", "דעת", "או", "דלמא", "מצוה", "דיליה", "היא", "וניחא", "ליה", "למיעבדיה"]
def paragraph2 : List String := ["תא", "שמע", "תורם", "את", "תרומותיו", "ואת", "מעשרותיו", "לדעתו", "במאי", "עסקינן", "אילימא", "מן", "בעל", "הכרי", "על", "של", "בעל", "הכרי", "ולדעתו", "דמאן", "אילימא", "לדעתו", "דיליה", "מאן", "שוויה", "שליח"]
def paragraph3 : List String := ["אלא", "לדעתו", "דבעל", "הכרי", "הא", "קמהני", "ליה", "דקעביד", "שליחותיה", "אלא", "משלו", "על", "של", "הכרי", "ולדעתו", "דמאן", "אילימא", "לדעתו", "דבעל", "הכרי", "הא", "קמהני", "ליה", "אלא", "לאו", "לדעתיה", "דנפשיה", "ומשלו", "תורם", "על", "של", "חבירו", "ואי", "אמרת", "צריך", "דעת", "הא", "קמהני", "ליה", "אלא", "לאו", "אין", "צריך", "דעת"]
def paragraph4 : List String := ["לעולם", "משל", "בעל", "הכרי", "על", "בעל", "הכרי", "כדאמר", "רבא", "באומר", "כל", "הרוצה", "לתרום", "יבא", "ויתרום", "הכא", "נמי", "באומר", "וכו'"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev acceptable (consent appointed : Bool) := consent && !appointed
abbrev invitation (_ownGiftNeedsConsent : Bool) := acceptable true false

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 106).take 1 = ["רבא"]) else
  false

theorem textualCase (c a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 9 = ["התורם", "משלו", "על", "של", "חבירו", "צריך", "דעתו", "או", "לא"] ∧
     (words.drop 51).take 3 = ["מאן", "שוויה", "שליח"] ∧
     (words.drop 58).take 5 = ["הא", "קמהני", "ליה", "דקעביד", "שליחותיה"]) ∧
    (acceptable c a = true ↔ c = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 98).take 15 = ["לעולם", "משל", "בעל", "הכרי", "על", "בעל", "הכרי", "כדאמר", "רבא", "באומר", "כל", "הרוצה", "לתרום", "יבא", "ויתרום"]) ∧
    (invitation b = true ∧ invitation b = invitation (!b)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OpenInvitationToSeparateTeruma
