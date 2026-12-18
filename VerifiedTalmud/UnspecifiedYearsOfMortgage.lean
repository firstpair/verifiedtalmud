import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 110a:3–5. The creditor claims three years and the debtor two. The flag marks the view that the land stays with its owner (Rav Yehuda); the other view, that the produce stays with whoever ate it, is Rav Kahana’s. The first flag marks a matter that can later be clarified (the witnesses to the document may appear), the second that the produce was already eaten. The court does not trouble itself twice, so the produce stays with the one who ate it only when both hold. -/
namespace Talmud.UnspecifiedYearsOfMortgage
open Catalog

def paragraph3 : List String := ["ההוא", "שטרא", "דהוה", "כתיב", "ביה", "שנין", "סתמא", "מלוה", "אמר", "שלש", "לוה", "אמר", "שתים", "קדים", "מלוה", "ואכלינהו", "לפירי", "מי", "נאמן", "רב", "יהודה", "אמר", "קרקע", "בחזקת", "בעליה", "קיימא", "רב", "כהנא", "אמר", "פירות", "בחזקת", "אוכליהן", "קיימי"]
def paragraph4 : List String := ["והלכתא", "כוותיה", "דרב", "כהנא", "דאמר", "פירות", "בחזקת", "אוכליהן", "קיימי", "והא", "קי\"ל", "דהלכתא", "כוותיה", "דרב", "נחמן", "דאמר", "קרקע", "בחזקת", "בעליה", "עומדת"]
def paragraph5 : List String := ["התם", "מילתא", "דלא", "עבידא", "לאיגלויי", "היא", "הכא", "מילתא", "דעבידא", "לאיגלויי", "היא", "ואטרוחי", "בי", "דינא", "תרי", "זמני", "לא", "מטרחינן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev yearsCredited (landView : Bool) (creditorClaim debtorClaim : Nat) : Nat := if landView then debtorClaim else creditorClaim
abbrev holderWins (revealable consumed : Bool) := revealable && consumed

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 19).take 4 = ["רב", "יהודה", "אמר", "קרקע"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 46).take 3 = ["דרב", "נחמן", "דאמר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph3.drop 26).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase  :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 6 = ["מלוה", "אמר", "שלש", "לוה", "אמר", "שתים"]) ∧
    (yearsCredited true 3 2 = 2 ∧ yearsCredited false 3 2 = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 33).take 4 = ["והלכתא", "כוותיה", "דרב", "כהנא"]) ∧
    (holderWins true true = true ∧ holderWins false c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UnspecifiedYearsOfMortgage
