import VerifiedTalmud.Catalog
/-! 27a:1–3. The flags mark a time after the false testimony and a time after the witness was found to be conspiring. Rava treats the law of the conspiring witness as a novelty that applies only from the finding. -/
namespace Talmud.ConspiringWitnessFromWhen
open Catalog

def paragraph1 : List String := ["עד", "זומם", "אביי", "אמר", "למפרע", "הוא", "נפסל", "ורבא", "אמר", "מיכן", "ולהבא", "הוא", "נפסל"]
def paragraph2 : List String := ["אביי", "אמר", "למפרע", "הוא", "נפסל", "מעידנא", "דאסהיד", "רשע", "הוא", "והתורה", "אמרה", "(שמות", "כג,", "א)", "אל", "תשת", "ידך", "עם", "רשע", "אל", "תשת", "רשע", "עד"]
def paragraph3 : List String := ["רבא", "אמר", "מיכן", "ולהבא", "הוא", "נפסל", "עד", "זומם", "חידוש", "הוא", "מאי", "חזית", "דסמכת", "אהני", "סמוך", "אהני", "אין", "לך", "בו", "אלא", "משעת", "חידושו", "ואילך"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev unfitAbaye (afterTestimony afterConviction : Bool) := afterTestimony
abbrev unfitRava (afterTestimony afterConviction : Bool) := afterConviction

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 3 = ["אביי", "אמר", "למפרע"]) else
  if p = «rava» then decide ((words.drop 7).take 3 = ["ורבא", "אמר", "מיכן"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 11 = ["אביי", "אמר", "למפרע", "הוא", "נפסל", "ורבא", "אמר", "מיכן", "ולהבא", "הוא", "נפסל"]) ∧
    (unfitAbaye true false = true ∧ unfitRava true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 52).take 7 = ["אין", "לך", "בו", "אלא", "משעת", "חידושו", "ואילך"]) ∧
    (unfitRava a c = c) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.ConspiringWitnessFromWhen
