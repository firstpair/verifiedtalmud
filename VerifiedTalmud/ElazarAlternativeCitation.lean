import VerifiedTalmud.Catalog
/-! 33b:1. Expand the alternative abbreviation as Rabbi Joshua ben Levi. Separate the opinion about speech from the subsequent question introducing a citation. This is a conditional elimination of one candidate. The text itself retains both possibilities. -/
namespace Talmud.ElazarAlternativeCitation
open Catalog

def words : List String := ["על", "המעשר", "ר'", "אלעזר", "בר'", "יוסי", "אומר", "על", "לשון", "הרע", "אמר", "רבא", "ואיתימא", "ריב\"ל", "מאי", "קראה", "(תהלים", "סג,", "יב)", "והמלך", "ישמח", "באלהים", "יתהלל", "כל", "הנשבע", "בו", "כי", "יסכר", "פי", "דוברי", "שקר"]

def candidates : List Person := [«rava»,«rabbi-yehoshua-b-levi»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 3).take 1 = ["אלעזר"]) else
  if p = «rava» then decide ((words.drop 11).take 1 = ["רבא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 13).take 1 = ["ריב\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 2).take 8 = ["ר'", "אלעזר", "בר'", "יוסי", "אומר", "על", "לשון", "הרע"] ∧
     (words.drop 10).take 4 = ["אמר", "רבא", "ואיתימא", "ריב\"ל"]) ∧
    («rabbi-elazar-b-yose» ∉ candidates ∧ candidates.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person) :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 10).take 6 = ["אמר", "רבא", "ואיתימא", "ריב\"ל", "מאי", "קראה"]) ∧
    (p ∈ candidates → p ≠ «rava» → p = «rabbi-yehoshua-b-levi») := by
  refine ⟨by decide, ?_⟩
  simp [candidates]
  intro h hn
  exact h.resolve_left hn

end Talmud.ElazarAlternativeCitation
