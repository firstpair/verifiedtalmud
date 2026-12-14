import VerifiedTalmud.Catalog
/-! 16b:24–25. The flag records that a study session was set at the grave. The second flag is the unknown assignment of the first answer. Whichever it is, exactly one of Rabbi Natan and the Rabbis said three. -/
namespace Talmud.AcademyAtTheGrave
open Catalog

def paragraph24 : List String := ["(דברי", "הימים", "ב", "לב,", "לג)", "וכבוד", "עשו", "לו", "במותו", "מלמד", "שהושיבו", "ישיבה", "על", "קברו"]
def paragraph25 : List String := ["פליגי", "בה", "ר'", "נתן", "ורבנן", "חד", "אמר", "שלשה"]

def words : List String := paragraph24 ++ paragraph25
abbrev honored (academy : Bool) := academy
abbrev saysThree (natan assign : Bool) := natan == assign

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 17).take 1 = ["נתן"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 9).take 5 = ["מלמד", "שהושיבו", "ישיבה", "על", "קברו"]) ∧
    (honored y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 14).take 8 = ["פליגי", "בה", "ר'", "נתן", "ורבנן", "חד", "אמר", "שלשה"]) ∧
    (saysThree true a ≠ saysThree false a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AcademyAtTheGrave
