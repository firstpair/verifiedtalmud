import VerifiedTalmud.Catalog
/-! 33a:11–12. Count payment in halves of the damage. A true second flag selects Rabbi Akiva’s view. The baraita models an ox injuring a person on an ox injuring an ox. -/
namespace Talmud.InnocuousOxInjuringPerson
open Catalog

def paragraph11 : List String := ["אדם", "במועד", "ומועד", "באדם", "משלם", "במותר", "נזק", "שלם", "אדם", "בתם", "ותם", "באדם", "אדם", "בתם", "משלם", "במותר", "נזק", "שלם", "תם", "באדם", "משלם", "במותר", "חצי", "נזק", "ר'", "עקיבא", "אומר", "אף", "תם", "שחבל", "באדם", "משלם", "במותר", "נזק", "שלם:"]
def paragraph12 : List String := ["גמ׳", "ת\"ר", "(שמות", "כא,", "לא)", "כמשפט", "הזה", "יעשה", "לו", "כמשפט", "שור", "בשור", "כך", "משפט", "שור", "באדם", "מה", "שור", "בשור", "תם", "משלם", "חצי", "נזק", "ומועד", "נזק", "שלם", "אף", "שור", "באדם", "תם", "משלם", "חצי", "נזק", "ומועד", "נזק", "שלם"]

def words : List String := paragraph11 ++ paragraph12
abbrev share (forewarned akiva : Bool) : Nat := if forewarned || akiva then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 25).take 1 = ["עקיבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 24).take 11 = ["ר'", "עקיבא", "אומר", "אף", "תם", "שחבל", "באדם", "משלם", "במותר", "נזק", "שלם:"]) ∧
    (share f true = 2) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 61).take 10 = ["אף", "שור", "באדם", "תם", "משלם", "חצי", "נזק", "ומועד", "נזק", "שלם"]) ∧
    (share f false = 1 ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.InnocuousOxInjuringPerson
