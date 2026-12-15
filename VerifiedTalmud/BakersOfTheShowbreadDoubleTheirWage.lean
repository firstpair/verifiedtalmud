import VerifiedTalmud.Catalog
/-! 38a:7–8. They could bake like them but could not take the bread out of the oven as they did. The first flag is baking skill; the second removal skill. The Sages doubled their wage: they had taken twelve maneh a day and now took twenty-four. The flag is the doubling; the number is the former daily wage. -/
namespace Talmud.BakersOfTheShowbreadDoubleTheirWage
open Catalog

def paragraph7 : List String := ["גמ׳", "ת\"ר", "בית", "גרמו", "היו", "בקיאין", "במעשה", "לחם", "הפנים", "ולא", "רצו", "ללמד", "שלחו", "חכמים", "והביאו", "אומנין", "מאלכסנדריא", "של", "מצרים", "והיו", "יודעין", "לאפות", "כמותן", "ולא", "היו", "יודעין", "לרדות", "כמותן", "שהללו", "מסיקין", "מבחוץ", "ואופין", "מבחוץ", "והללו", "מסיקין", "מבפנים", "ואופין", "מבפנים", "הללו", "פיתן", "מתעפשת", "והללו", "אין", "פיתן", "מתעפשת"]
def paragraph8 : List String := ["כששמעו", "חכמים", "בדבר", "אמרו", "כל", "מה", "שברא", "הקב\"ה", "לכבודו", "בראו", "שנאמר", "(ישעיהו", "מג,", "ז)", "כל", "הנקרא", "בשמי", "ולכבודי", "בראתיו", "וחזרו", "בית", "גרמו", "למקומן", "שלחו", "להם", "חכמים", "ולא", "באו", "כפלו", "להם", "שכרן", "ובאו", "בכל", "יום", "היו", "נוטלין", "שנים", "עשר", "מנה", "והיום", "עשרים", "וארבעה", "ר'", "יהודה", "אומר", "בכל", "יום", "עשרים", "וארבעה", "והיום", "ארבעים", "ושמונה"]

def words : List String := paragraph7 ++ paragraph8
abbrev matchedSkill (bake removeFromOven : Bool) := bake && removeFromOven
abbrev dailyWage (doubled : Bool) (base : Nat) : Nat := if doubled then 2 * base else base

theorem textualCase (b : Bool) :
    ((words.drop 19).take 9 = ["והיו", "יודעין", "לאפות", "כמותן", "ולא", "היו", "יודעין", "לרדות", "כמותן"]) ∧
    (matchedSkill b false = false ∧ matchedSkill true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (n : Nat) :
    ((words.drop 77).take 10 = ["בכל", "יום", "היו", "נוטלין", "שנים", "עשר", "מנה", "והיום", "עשרים", "וארבעה"]) ∧
    (dailyWage true 12 = 24 ∧ dailyWage false n = n) := by
  refine ⟨by decide, ?_⟩
  simp [dailyWage]

end Talmud.BakersOfTheShowbreadDoubleTheirWage
