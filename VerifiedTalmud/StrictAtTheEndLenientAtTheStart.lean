import VerifiedTalmud.Catalog
/-! 88a:10–11. The first flag marks the strictness at the end, the second the leniency at the start. Rabbi Zeira would have neither. The first flag marks concern for a woman left unable to remarry, the second the strict penalty if the witness is wrong. Because of that concern, and since the penalty deters a false report, they were lenient. -/
namespace Talmud.StrictAtTheEndLenientAtTheStart
open Catalog

def paragraph10 : List String := ["אמר", "ר'", "זירא", "מתוך", "חומר", "שהחמרת", "עליה", "בסופה", "הקלת", "עליה", "בתחלה", "לא", "ליחמיר", "ולא", "ליקיל"]
def paragraph11 : List String := ["משום", "עיגונא", "אקילו", "בה", "רבנן:"]

def words : List String := paragraph10 ++ paragraph11
abbrev zeiraWants (strictAtEnd lenientAtStart : Bool) := !strictAtEnd && !lenientAtStart
abbrev oneWitnessAccepted (agunah strictPenalty : Bool) := agunah && strictPenalty

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["אמר", "ר'", "זירא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 11).take 4 = ["לא", "ליחמיר", "ולא", "ליקיל"]) ∧
    (zeiraWants false false = true ∧ zeiraWants true l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 15).take 4 = ["משום", "עיגונא", "אקילו", "בה"]) ∧
    (oneWitnessAccepted true true = true ∧ oneWitnessAccepted false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StrictAtTheEndLenientAtTheStart
