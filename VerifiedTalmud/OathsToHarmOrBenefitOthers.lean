import VerifiedTalmud.Catalog
/-! 27a:4–7. Kinds: 0 to annul a mitzva, 1 to perform a mitzva, 2 to harm oneself, 3 to harm others, 4 to benefit others. Oaths about mitzvot carry no liability; an oath to harm oneself does, since it is within his power. An oath to harm others carries no liability, since that is not his to permit. The word “or” includes an oath to benefit others. -/
namespace Talmud.OathsToHarmOrBenefitOthers
open Catalog

def paragraph4 : List String := ["גמ׳", "ת\"ר", "יכול", "נשבע", "לבטל", "את", "המצוה", "ולא", "ביטל", "יהא", "חייב", "ת\"ל", "(ויקרא", "ה,", "ד)", "להרע", "או", "להיטיב", "מה", "הטבה", "רשות", "אף", "הרעה", "רשות", "אוציא", "נשבע", "לבטל", "את", "המצוה", "ולא", "ביטל", "שהוא", "פטור"]
def paragraph5 : List String := ["יכול", "נשבע", "לקיים", "את", "המצוה", "ולא", "קיים", "שיהא", "חייב", "ת\"ל", "להרע", "או", "להיטיב", "מה", "הרעה", "רשות", "אף", "הטבה", "רשות", "אוציא", "נשבע", "לקיים", "את", "המצוה", "ולא", "קיים", "שהוא", "פטור"]
def paragraph6 : List String := ["יכול", "נשבע", "להרע", "לעצמו", "ולא", "הרע", "יכול", "יהא", "פטור", "ת\"ל", "להרע", "או", "להיטיב", "מה", "הטבה", "רשות", "אף", "הרעה", "רשות", "אביא", "נשבע", "להרע", "לעצמו", "ולא", "הרע", "שהרשות", "בידו"]
def paragraph7 : List String := ["יכול", "נשבע", "להרע", "לאחרים", "ולא", "הרע", "שיהא", "חייב", "ת\"ל", "להרע", "או", "להיטיב", "מה", "הטבה", "רשות", "אף", "הרעה", "רשות", "אוציא", "נשבע", "להרע", "לאחרים", "ולא", "הרע", "שאין", "הרשות", "בידו", "מנין", "לרבות", "הטבת", "אחרים", "ת\"ל", "או", "להיטיב", "ואיזו", "היא", "הרעת", "אחרים", "אכה", "את", "פלוני", "ואפצע", "את", "מוחו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev liableOath (kind : Nat) : Bool := kind == 2 || kind == 4

theorem textualCase  :
    ((words.drop 80).take 8 = ["אביא", "נשבע", "להרע", "לעצמו", "ולא", "הרע", "שהרשות", "בידו"]) ∧
    (liableOath 0 = false ∧ liableOath 1 = false ∧ liableOath 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 115).take 7 = ["מנין", "לרבות", "הטבת", "אחרים", "ת\"ל", "או", "להיטיב"]) ∧
    (liableOath 3 = false ∧ liableOath 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathsToHarmOrBenefitOthers
