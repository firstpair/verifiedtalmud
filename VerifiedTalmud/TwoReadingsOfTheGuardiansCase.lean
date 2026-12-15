import VerifiedTalmud.Catalog
/-! 40a:1–2. Read the first abbreviation as Yehudah and the second as Eliezer ben Yaakov per the translation. Compare only no care and reduced care. No numbered Eliezer identity is assumed. Identify the unqualified tanna Yaakov with the indexed ben Qorshai. Assume the other grounds for collection from the animal are satisfied. -/
namespace Talmud.TwoReadingsOfTheGuardiansCase
open Catalog

def paragraph1 : List String := ["אי", "לר\"י", "דעבד", "ליה", "שמירה", "פחותה", "ולא", "עבד", "ליה", "שמירה", "מעולה", "אי", "לר\"א", "בן", "יעקב", "דלא", "עביד", "ליה", "שמירה", "כלל"]
def paragraph2 : List String := ["דתניא", "ר\"א", "בן", "יעקב", "אומר", "אחד", "תם", "ואחד", "מועד", "ששמרן", "שמירה", "פחותה", "פטורין", "והא", "קמ\"ל", "ר'", "יעקב", "דמעמידין", "להן", "אפוטרופין", "לתם", "לגבות", "מגופו"]

def words : List String := paragraph1 ++ paragraph2
abbrev exempt (yehudah reduced : Bool) := reduced && !yehudah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["לר\"י"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 36).take 2 = ["יעקב", "דמעמידין"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 0).take 11 = ["אי", "לר\"י", "דעבד", "ליה", "שמירה", "פחותה", "ולא", "עבד", "ליה", "שמירה", "מעולה"] ∧
     (words.drop 11).take 9 = ["אי", "לר\"א", "בן", "יעקב", "דלא", "עביד", "ליה", "שמירה", "כלל"]) ∧
    ((exempt true r ≠ exempt false r) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 25).take 8 = ["אחד", "תם", "ואחד", "מועד", "ששמרן", "שמירה", "פחותה", "פטורין"] ∧
     (words.drop 37).take 6 = ["דמעמידין", "להן", "אפוטרופין", "לתם", "לגבות", "מגופו"]) ∧
    (exempt false r = false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoReadingsOfTheGuardiansCase
