import VerifiedTalmud.Catalog
/-! 46b:13–14. In the discussion of Abaye’s two-owner reading, the first version lets the owner of the cow rely on the claimant’s own prior approach to the calf’s owner. The alternative lets the cow’s owner plead a partner even absent the claimant’s admission. Compare the versions before the Gemara’s further objection. -/
namespace Talmud.WhichOwnerWasAskedFirst
open Catalog

def paragraph13 : List String := ["אלא", "דקדים", "תבעיה", "לבעל", "ולד", "תחלה", "דאמר", "ליה", "גלית", "אדעתך", "דשותפא", "אית", "לי"]
def paragraph14 : List String := ["איכא", "דאמרי", "אף", "על", "גב", "דקדים", "תבעיה", "לבעל", "פרה", "תחלה", "מצי", "מדחי", "ליה", "דאמר", "ליה", "מידע", "ידעי", "(אנא)", "דשותפא", "אית", "לי"]

def words : List String := paragraph13 ++ paragraph14
def context46bp10 : List String := ["אמר", "אביי", "חצי", "נזק", "אחד", "מארבעה", "בנזק", "ורביע", "נזק", "אחד", "משמנה", "בנזק"]
def context46bp11 : List String := ["ואי", "פרה", "וולד", "דחד", "נינהו", "ה\"נ", "דמצי", "א\"ל", "לבעל", "פרה", "ממה", "נפשך", "חצי", "נזק", "הב", "לי", "אלא", "לא", "צריכא", "דפרה", "דחד", "וולד", "דחד"]
def context46bp12 : List String := ["ואי", "דקדים", "תבעיה", "לבעל", "פרה", "תחלה", "הכי", "נמי", "דאמר", "ליה", "לבעל", "פרה", "פרה", "דידך", "אזיקתן", "הב", "לי", "ראיה", "דאית", "לך", "שותפי"]
def deflect (independent calfFirst : Bool) := independent || calfFirst
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context46bp10.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (first : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 5 = ["דקדים", "תבעיה", "לבעל", "ולד", "תחלה"] ∧
     (words.drop 8).take 5 = ["גלית", "אדעתך", "דשותפא", "אית", "לי"]) ∧
    (((context46bp11.drop 19).take 4 = ["דפרה", "דחד", "וולד", "דחד"] ∧ (context46bp12.drop 15).take 6 = ["הב", "לי", "ראיה", "דאית", "לך", "שותפי"]) ∧ (deflect false first ≠ deflect false (!first) ∧ (deflect false first = true ↔ first = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases first <;> decide

theorem consequence (first : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 15).take 8 = ["אף", "על", "גב", "דקדים", "תבעיה", "לבעל", "פרה", "תחלה"] ∧
     (words.drop 28).take 6 = ["מידע", "ידעי", "(אנא)", "דשותפא", "אית", "לי"]) ∧
    (((context46bp11.drop 19).take 4 = ["דפרה", "דחד", "וולד", "דחד"]) ∧ (deflect true first ≠ deflect false first ↔ first = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases first <;> decide

end Talmud.WhichOwnerWasAskedFirst
