import VerifiedTalmud.Catalog
/-! 114b:4. Separate possession of the leaves from a valuable scent retained by the cloak. The account of Rabba bar Avuha turns on that distinction, without assigning a monetary value to spiritual merit. Take the stated twelve thousand dinars as the entire amount available to divide among the sons-in-law. No count of recipients or equal split is assumed. -/
namespace Talmud.TheFragranceOfTheCloak
open Catalog

def words : List String := ["כי", "הוה", "נפיק", "שמע", "דקאמר", "מאן", "קא", "אכיל", "לעלמיה", "כרבה", "בר", "אבוה", "נפץ", "שדנהו", "אפילו", "הכי", "אתייה", "לגלימיה", "סחט", "גלימא", "ריחא", "זבניה", "בתריסר", "אלפי", "דינרי", "פלגינהו", "לחתנוותיה"]

def carried (leaves fragrance : Bool) := leaves || fragrance
def retained (distributed : Nat) := 12000 - distributed

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 9).take 3 = ["כרבה", "בר", "אבוה"]) else
  false

theorem textualCase (scent : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 5).take 7 = ["מאן", "קא", "אכיל", "לעלמיה", "כרבה", "בר", "אבוה"] ∧
     (words.drop 12).take 2 = ["נפץ", "שדנהו"] ∧
     (words.drop 14).take 7 = ["אפילו", "הכי", "אתייה", "לגלימיה", "סחט", "גלימא", "ריחא"]) ∧
    (carried true scent = carried false scent ↔ scent = true) := by
  refine ⟨by decide, ?_⟩
  cases scent <;> decide

theorem consequence (g : Nat) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 21).take 6 = ["זבניה", "בתריסר", "אלפי", "דינרי", "פלגינהו", "לחתנוותיה"]) ∧
    (g ≤ 12000 → (retained g = 0 ↔ g = 12000) ∧ retained g + g = 12000) := by
  refine ⟨by decide, ?_⟩
  unfold retained
  omega

end Talmud.TheFragranceOfTheCloak
