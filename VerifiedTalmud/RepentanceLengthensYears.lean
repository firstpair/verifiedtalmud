import VerifiedTalmud.Catalog
/-! 86b:4. The first flag marks the wicked man, the second his repentance; when he turns from his wickedness “he shall live”. Rabbi Yonatan, his teacher, is left unnamed (see report). The numbers are his allotted years and the years added; repentance lengthens his years, while without it they stay as allotted. -/
namespace Talmud.RepentanceLengthensYears
open Catalog

def words : List String := ["אמר", "ר'", "שמואל", "בר", "נחמני", "אמר", "ר'", "יונתן", "גדולה", "תשובה", "שמארכת", "שנותיו", "של", "אדם", "שנאמר", "(יחזקאל", "יח,", "כז)", "ובשוב", "רשע", "מרשעתו", "(חיו)", "יחיה"]

abbrev lives (wicked repents : Bool) := !wicked || repents
abbrev yearsAfter (base added : Nat) (repents : Bool) : Nat := if repents then base + added else base

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 0).take 5 = ["אמר", "ר'", "שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 8).take 6 = ["גדולה", "תשובה", "שמארכת", "שנותיו", "של", "אדם"]) ∧
    (lives true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 18).take 3 = ["ובשוב", "רשע", "מרשעתו"]) ∧
    (yearsAfter 50 10 true = 60 ∧ yearsAfter 50 10 false = 50) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RepentanceLengthensYears
