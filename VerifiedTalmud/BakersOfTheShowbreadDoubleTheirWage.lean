import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38a:7–8. The Alexandrian bakers matched the House of Garmu in baking but could not match them in removal from the oven. The House of Garmu’s wage doubled in both accounts, from twelve to twenty-four maneh or, according to Rabbi Yehuda, from twenty-four to forty-eight. -/
namespace Talmud.BakersOfTheShowbreadDoubleTheirWage
open Catalog

def paragraph7 : List String := ["גמ׳", "ת\"ר", "בית", "גרמו", "היו", "בקיאין", "במעשה", "לחם", "הפנים", "ולא", "רצו", "ללמד", "שלחו", "חכמים", "והביאו", "אומנין", "מאלכסנדריא", "של", "מצרים", "והיו", "יודעין", "לאפות", "כמותן", "ולא", "היו", "יודעין", "לרדות", "כמותן", "שהללו", "מסיקין", "מבחוץ", "ואופין", "מבחוץ", "והללו", "מסיקין", "מבפנים", "ואופין", "מבפנים", "הללו", "פיתן", "מתעפשת", "והללו", "אין", "פיתן", "מתעפשת"]
def paragraph8 : List String := ["כששמעו", "חכמים", "בדבר", "אמרו", "כל", "מה", "שברא", "הקב\"ה", "לכבודו", "בראו", "שנאמר", "(ישעיהו", "מג,", "ז)", "כל", "הנקרא", "בשמי", "ולכבודי", "בראתיו", "וחזרו", "בית", "גרמו", "למקומן", "שלחו", "להם", "חכמים", "ולא", "באו", "כפלו", "להם", "שכרן", "ובאו", "בכל", "יום", "היו", "נוטלין", "שנים", "עשר", "מנה", "והיום", "עשרים", "וארבעה", "ר'", "יהודה", "אומר", "בכל", "יום", "עשרים", "וארבעה", "והיום", "ארבעים", "ושמונה"]

def words : List String := paragraph7 ++ paragraph8
abbrev matchedSkill (bake removeFromOven : Bool) := bake && removeFromOven
abbrev dailyWage (doubled : Bool) (base : Nat) : Nat := if doubled then 2 * base else base

def inPassage (p : Person) : Bool :=
  if p = «house-of-garmu» then decide ((words.drop 2).take 2 = ["בית", "גרמו"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 87).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «house-of-garmu» = true ∧
     (words.drop 19).take 9 = ["והיו", "יודעין", "לאפות", "כמותן", "ולא", "היו", "יודעין", "לרדות", "כמותן"]) ∧
    (matchedSkill b false = false ∧ matchedSkill true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (n : Nat) :
    (inPassage «house-of-garmu» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 77).take 10 = ["בכל", "יום", "היו", "נוטלין", "שנים", "עשר", "מנה", "והיום", "עשרים", "וארבעה"]) ∧
    (dailyWage true 12 = 24 ∧ dailyWage true 24 = 48 ∧ dailyWage false n = n) := by
  refine ⟨by decide, ?_⟩
  simp [dailyWage]

end Talmud.BakersOfTheShowbreadDoubleTheirWage
