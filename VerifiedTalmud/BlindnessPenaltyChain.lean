import VerifiedTalmud.Catalog
/-! 86b:21–23. For the blind person in Rabbi Yehuda’s account, the first analogy transfers the exile exemption to capital punishment and the second carries it to lashes. A separate baraita supplies the exclusion for humiliation. Model only the exclusion, leaving its precise application to the continuation. -/
namespace Talmud.BlindnessPenaltyChain
open Catalog

def paragraph21 : List String := ["חייבי", "מיתות", "ב\"ד", "אתיא", "רוצח", "רוצח", "מחייבי", "גליות"]
def paragraph22 : List String := ["חייבי", "מלקיות", "אתיא", "רשע", "רשע", "מחייבי", "מיתות", "בית", "דין"]
def paragraph23 : List String := ["תניא", "אידך", "ר'", "יהודה", "אומר", "סומא", "אין", "לו", "בושת"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
def capitalExempt (exileExempt : Bool) := exileExempt
def lashesExempt (exileExempt : Bool) := capitalExempt exileExempt
def exempt (exileExempt : Bool) (humiliation : Bool) :=
  if humiliation then true else lashesExempt exileExempt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase (exile : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 5 = ["אתיא", "רוצח", "רוצח", "מחייבי", "גליות"] ∧
     (words.drop 10).take 7 = ["אתיא", "רשע", "רשע", "מחייבי", "מיתות", "בית", "דין"]) ∧
    (lashesExempt exile = exile) := by
  refine ⟨by decide, ?_⟩
  cases exile <;> decide

theorem consequence (exile : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 9 = ["תניא", "אידך", "ר'", "יהודה", "אומר", "סומא", "אין", "לו", "בושת"]) ∧
    (exempt exile true = true ∧ exempt exile false = exile) := by
  refine ⟨by decide, ?_⟩
  cases exile <;> decide

end Talmud.BlindnessPenaltyChain
