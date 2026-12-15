import VerifiedTalmud.Catalog
/-! 7a:17–18. Contrast detention pending proof with Rabbi Yosei’s retention of validity. Usability here leaves the amount open. The objection tests full collection after authentication against the garment analogy. Measure the face value in two equal lots. -/
namespace Talmud.JudicialCustodyAndTheWholeNote
open Catalog

def paragraph17 : List String := ["נפל", "ליד", "דיין", "לא", "יוציאו", "עולמית", "ר'", "יוסי", "אומר", "הרי", "הוא", "בחזקתו"]
def paragraph18 : List String := ["אמר", "מר", "יתקיים", "השטר", "בחותמיו", "וגבי", "ליה", "מלוה", "כוליה", "ולית", "ליה", "מתני'", "שנים", "אוחזין", "כו'"]

def words : List String := paragraph17 ++ paragraph18
abbrev usable (presumption proof : Bool) := presumption || proof
abbrev divided (half : Nat) := half

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 6 = ["נפל", "ליד", "דיין", "לא", "יוציאו", "עולמית"] ∧
     (words.drop 6).take 6 = ["ר'", "יוסי", "אומר", "הרי", "הוא", "בחזקתו"]) ∧
    (usable true p ≠ usable false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (h : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 7 = ["יתקיים", "השטר", "בחותמיו", "וגבי", "ליה", "מלוה", "כוליה"] ∧
     (words.drop 24).take 2 = ["שנים", "אוחזין"]) ∧
    (divided h < h+h ↔ 0 < h) := by
  refine ⟨by decide, ?_⟩
  unfold divided
  omega

end Talmud.JudicialCustodyAndTheWholeNote
