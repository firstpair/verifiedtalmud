import VerifiedTalmud.Catalog
/-! 153b:14–15. The first flag marks a Shabbat prohibition, the second one of the excepted kinds. The wording implies a prohibition that carries neither. Driving an animal is the first suggestion; Shabbat limits, on Rabbi Akiva’s view, and kindling, on Rabbi Yose’s, are the other candidates. The count is one with each view adding one. -/
namespace Talmud.ProhibitionsWithoutStoningOrOffering
open Catalog

def paragraph14 : List String := ["ועוד", "תנן", "המחלל", "את", "השבת", "בדבר", "שחייבין", "על", "שגגתו", "חטאת", "ועל", "זדונו", "סקילה", "מכלל", "דאיכא", "מידי", "דאין", "חייבין", "על", "שגגתו", "חטאת", "ולא", "על", "זדונו", "סקילה"]
def paragraph15 : List String := ["ומאי", "ניהו", "לאו", "דמחמר", "לא", "תחומין", "ואליבא", "דר\"ע", "והבערה", "אליבא", "דר'", "יוסי"]

def words : List String := paragraph14 ++ paragraph15
abbrev stoningAndOffering (isLabor exception : Bool) : Bool := isLabor && !exception
abbrev exceptions (akivaLimits yoseKindling : Bool) : Nat := 1 + (if akivaLimits then 1 else 0) + (if yoseKindling then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 32).take 1 = ["דר\"ע"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 35).take 2 = ["דר'", "יוסי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 8 = ["מכלל", "דאיכא", "מידי", "דאין", "חייבין", "על", "שגגתו", "חטאת"]) ∧
    (stoningAndOffering m true = false ∧ stoningAndOffering true false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 29).take 5 = ["לא", "תחומין", "ואליבא", "דר\"ע", "והבערה"]) ∧
    (exceptions true true = 3 ∧ exceptions false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProhibitionsWithoutStoningOrOffering
