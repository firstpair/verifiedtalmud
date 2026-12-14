import VerifiedTalmud.Catalog
/-! 42a:6–7. The first flag says the verse states “male” and “female”, the second that the view is Rabbi Eliezer’s. Wherever both are stated, those two are excluded. Since male and female are not stated for bird offerings, they are not excluded there, on any view. -/
namespace Talmud.TumtumExcludedWhereMaleAndFemaleAreSaid
open Catalog

def paragraph6 : List String := ["ר\"א", "אומר", "טומטום", "ואנדרוגינוס", "אין", "מטמאין", "בגדים", "אבית", "הבליעה", "שהיה", "ר\"א", "אומר", "כל", "מקום", "שנאמר", "זכר", "ונקבה", "אתה", "מוציא", "טומטום", "ואנדרוגינוס", "מביניהם"]
def paragraph7 : List String := ["ועוף", "הואיל", "ולא", "נאמר", "בו", "זכר", "ונקבה", "אין", "אתה", "מוציא", "טומטום", "ואנדרוגינוס", "מביניהם", "סמי", "מיכן", "טומטום"]

def words : List String := paragraph6 ++ paragraph7
abbrev excluded (maleFemaleStated eliezerView : Bool) : Bool := maleFemaleStated && eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 3 = ["ר\"א", "אומר", "טומטום"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 10 = ["כל", "מקום", "שנאמר", "זכר", "ונקבה", "אתה", "מוציא", "טומטום", "ואנדרוגינוס", "מביניהם"]) ∧
    (excluded true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 23).take 6 = ["הואיל", "ולא", "נאמר", "בו", "זכר", "ונקבה"]) ∧
    (excluded false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TumtumExcludedWhereMaleAndFemaleAreSaid
