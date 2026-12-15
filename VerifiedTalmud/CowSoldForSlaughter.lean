import VerifiedTalmud.Catalog
/-! 15a:10–11. Rav Ḥisda asked why; Rav Huna answered that the buyer can be presumed to have bought it for slaughter. The first flag marks a sale for slaughter, the second an animal the buyer could test by its owner’s voice. An animal sold through a middleman does not know the buyer’s voice, so the testing concern does not arise; Rav Adda is left unnamed because several catalog entries share the name. -/
namespace Talmud.CowSoldForSlaughter
open Catalog

def paragraph10 : List String := ["רב", "אדא", "שרא", "לזבוני", "חמרא", "אידא", "דספסירא", "אי", "משום", "נסיוני", "הא", "לא", "ידעה", "לקליה", "דאזלא", "מחמתיה", "ואי", "משום", "שאלה", "ושכירות", "כיון", "דלא", "דידיה", "היא", "לא", "מושיל", "ולא", "מוגר", "ועוד", "משום", "דלא", "ניגלי", "ביה", "מומא"]
def paragraph11 : List String := ["רב", "הונא", "זבין", "ההיא", "פרה", "לעובד", "כוכבים", "אמר", "ליה", "רב", "חסדא", "מ\"ט", "עבד", "מר", "הכי", "אמר", "ליה", "אימור", "לשחיטה", "זבנה"]

def words : List String := paragraph10 ++ paragraph11
abbrev permitted (forSlaughter testable : Bool) : Bool := forSlaughter || !testable

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 34).take 2 = ["רב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 41).take 4 = ["אמר", "ליה", "רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 51).take 3 = ["אימור", "לשחיטה", "זבנה"]) ∧
    (permitted true true = true ∧ permitted false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 11).take 3 = ["לא", "ידעה", "לקליה"]) ∧
    (permitted f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.CowSoldForSlaughter
