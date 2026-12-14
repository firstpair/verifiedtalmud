import VerifiedTalmud.Catalog
/-! 89a:12–13. The numbers are quarter-litra weights on each pan. He does not weigh three quarter-weights one by one; he puts a litra weight on one side and a quarter weight with the meat, leaving three quarters of meat. The flag marks weighing all at once. He weighs them together and gives one tilt for all, not ten tilts for ten separate weighings. -/
namespace Talmud.ThreeQuartersOfALitra
open Catalog

def paragraph12 : List String := ["ת\"ר", "היה", "מבקש", "ממנו", "שלשה", "רבעי", "ליטרא", "לא", "יאמר", "לו", "שקול", "לי", "שלשה", "רבעי", "ליטרא", "אחת", "אחת", "אלא", "שוקל", "ליטרא", "ומניח", "רביע", "ליטרא", "עם", "הבשר"]
def paragraph13 : List String := ["ת\"ר", "היה", "מבקש", "ממנו", "עשר", "ליטרין", "לא", "יאמר", "לו", "שקול", "לי", "אחת", "אחת", "והכריע", "אלא", "שוקל", "לו", "כולן", "בבת", "אחת", "ונותן", "הכרע", "אחד", "לכולן"]

def words : List String := paragraph12 ++ paragraph13
abbrev meatQuarters (weightSide meatSide : Nat) : Nat := weightSide - meatSide
abbrev tilts (litra : Nat) (together : Bool) : Nat := if together then 1 else litra

theorem textualCase (q : Nat) :
    ((words.drop 17).take 8 = ["אלא", "שוקל", "ליטרא", "ומניח", "רביע", "ליטרא", "עם", "הבשר"]) ∧
    (meatQuarters 4 1 = 3 ∧ meatQuarters (q + 1) 1 = q) := by
  refine ⟨by decide, ?_⟩
  unfold meatQuarters
  omega

theorem consequence (t : Bool) :
    ((words.drop 39).take 10 = ["אלא", "שוקל", "לו", "כולן", "בבת", "אחת", "ונותן", "הכרע", "אחד", "לכולן"]) ∧
    (tilts 10 true = 1 ∧ tilts 10 t = (if t then 1 else 10)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ThreeQuartersOfALitra
