import VerifiedTalmud.Catalog
/-! 19b:12–13. Encode only the logical complement between the two reported verdicts within the stated domain. Distinguish a literal reading from the relational wording in the verse. Test only the lexical interpretation. -/
namespace Talmud.TheTwoRitesAndTheirComplementaryCases
open Catalog

def paragraph12 : List String := ["מתני׳", "השוחט", "מן", "הצדדין", "שחיטתו", "כשרה", "המולק", "מן", "הצדדין", "מליקתו", "פסולה", "השוחט", "מן", "העורף", "שחיטתו", "פסולה", "המולק", "מן", "העורף", "מליקתו", "כשירה", "השוחט", "מן", "הצואר", "שחיטתו", "כשרה", "המולק", "מן", "הצואר", "מליקתו", "פסולה", "שכל", "העורף", "כשר", "למליקה", "וכל", "הצואר", "כשר", "לשחיטה", "נמצא", "כשר", "בשחיטה", "פסול", "במליקה", "כשר", "במליקה", "פסול", "בשחיטה:"]
def paragraph13 : List String := ["גמ׳", "מאי", "עורף", "אילימא", "עורף", "ממש", "מאי", "אריא", "שוחט", "אפילו", "מולק", "נמי", "(ויקרא", "ה,", "ח)", "ממול", "ערפו", "אמר", "רחמנא", "ולא", "ערפו", "אלא", "מאי", "עורף", "ממול", "עורף", "כדקתני", "סיפא", "כל", "העורף", "כשר", "למליקה"]

def words : List String := paragraph12 ++ paragraph13
abbrev rulings (oppositeNape : Bool) := (!oppositeNape,oppositeNape)
abbrev admitted (literalNape oppositeNape : Bool) := !literalNape && oppositeNape

theorem textualCase (n : Bool) :
    ((words.drop 39).take 9 = ["נמצא", "כשר", "בשחיטה", "פסול", "במליקה", "כשר", "במליקה", "פסול", "בשחיטה:"]) ∧
    ((rulings n).1 ≠ (rulings n).2 ∧ ((rulings n).1 || (rulings n).2) = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    ((words.drop 63).take 6 = ["ממול", "ערפו", "אמר", "רחמנא", "ולא", "ערפו"] ∧
     (words.drop 69).take 5 = ["אלא", "מאי", "עורף", "ממול", "עורף"]) ∧
    (admitted true n = false ∧ admitted false n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TheTwoRitesAndTheirComplementaryCases
