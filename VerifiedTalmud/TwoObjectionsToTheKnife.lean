import VerifiedTalmud.Catalog
/-! 8a:12. Rav Naḥman reports a benefit distinction from Rabba bar Avuh, qualified by Rava. Let the ordinary improving task be true and allow the exceptional case to reverse its effect. Residue changes the answer just when benefit did not already bar this dedicated utensil. Model the two replies on the next side as satisfying prior cultic use but leaving no relevant fat. The old utensil and the one used only on wood then give the very same test. This is a comparison of the passage’s legal conditions. -/
namespace Talmud.TwoObjectionsToTheKnife
open Catalog

def words : List String := ["ותיפוק", "ליה", "משום", "שמנונית", "דאיסורא"]
def context8ap10 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "סכין", "של", "עבודת", "כוכבים", "מותר", "לשחוט", "בה", "ואסור", "לחתוך", "בה", "בשר", "מותר", "לשחוט", "בה", "מקלקל", "הוא", "ואסור", "לחתוך", "בה", "בשר", "מתקן", "הוא"]
def context8ap11 : List String := ["אמר", "רבא", "פעמים", "שהשוחט", "אסור", "במסוכנת", "ומחתך", "מותר", "באטמי", "דקיימין", "לקורבנא"]
def context8bp1 : List String := ["בחדשה"]
def context8bp2 : List String := ["חדשה", "בין", "לר'", "ישמעאל", "בין", "לר'", "עקיבא", "משמשי", "עבודת", "כוכבים", "הן", "ומשמשי", "עבודת", "כוכבים", "אינן", "אסורין", "עד", "שיעבדו", "איבעית", "אימא", "דפסק", "ביה", "גווזא", "לעבודת", "כוכבים", "ואיבעית", "אימא", "בישנה", "שליבנה", "באור"]


def barUse (dedicated benefit residue : Bool) := residue || (dedicated && benefit)
def exchange (task exceptionCase : Bool) := task != exceptionCase

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context8ap10.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((context8ap10.drop 4).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rava» then decide ((context8ap11.drop 1).take 1 = ["רבא"]) else
  false

theorem independence (task e : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["ותיפוק", "ליה", "משום", "שמנונית", "דאיסורא"]) ∧
    (barUse true (exchange task e) true ≠ barUse true (exchange task e) false ↔ task = e) := by
  refine ⟨by decide, ?_⟩
  cases task <;> cases e <;> decide

theorem reply (benefit : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (context8bp1.drop 0).take 1 = ["בחדשה"] ∧
     (context8bp2.drop 27).take 3 = ["בישנה", "שליבנה", "באור"] ∧
     (context8bp2.drop 20).take 5 = ["דפסק", "ביה", "גווזא", "לעבודת", "כוכבים"] ∧
     (words.drop 2).take 3 = ["משום", "שמנונית", "דאיסורא"]) ∧
    ((barUse true benefit false = true ↔ benefit = true) ∧ (barUse true benefit false ≠ barUse false benefit false ↔ benefit = true)) := by
  refine ⟨by decide, ?_⟩
  cases benefit <;> decide

end Talmud.TwoObjectionsToTheKnife
