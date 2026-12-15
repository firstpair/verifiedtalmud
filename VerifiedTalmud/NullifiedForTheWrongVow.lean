import VerifiedTalmud.Catalog
/-! 86b:4–5. The first flag marks that he knew who vowed and what was vowed, the second that he nullified again. If he mistook his wife for his daughter, or naziriteship for an offering, or figs for grapes, he must nullify again. The flags are as before. The Gemara asks whether “her” in the verse is precise, so that a nullification counts only for the woman and vow he meant; a correctly aimed nullification needs no repetition. -/
namespace Talmud.NullifiedForTheWrongVow
open Catalog

def paragraph4 : List String := ["מתני׳", "נדרה", "אשתו", "וסבור", "שנדרה", "בתו", "נדרה", "בתו", "וסבור", "שנדרה", "אשתו", "נדרה", "בנזיר", "וסבור", "שנדרה", "בקרבן", "נדרה", "בקרבן", "וסבור", "שנדרה", "בנזיר", "נדרה", "מתאנים", "וסבור", "שנדרה", "מן", "הענבים", "נדרה", "מן", "הענבים", "וסבור", "שנדרה", "מן", "התאנים", "הרי", "זה", "יחזור", "ויפר:"]
def paragraph5 : List String := ["גמ׳", "למימרא", "דיניא", "אותה", "דוקא", "הוא"]

def words : List String := paragraph4 ++ paragraph5
abbrev nullificationStands (knewWhoAndWhat repeated : Bool) : Bool := knewWhoAndWhat || repeated

theorem textualCase (r : Bool) :
    ((words.drop 34).take 4 = ["הרי", "זה", "יחזור", "ויפר:"]) ∧
    (nullificationStands false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 39).take 5 = ["למימרא", "דיניא", "אותה", "דוקא", "הוא"]) ∧
    (nullificationStands true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.NullifiedForTheWrongVow
