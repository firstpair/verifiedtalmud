import VerifiedTalmud.Catalog
/-! 92b:8. The human referent appears in the exposition and the dry bones in the verse. Count residual traces of a mitzvah figuratively. Dryness here means complete absence. -/
namespace Talmud.DryBonesAndTheResidueOfAMitzvah
open Catalog

def words : List String := ["ר'", "ירמיה", "בר", "אבא", "אמר", "אלו", "בני", "אדם", "שאין", "בהן", "לחלוחית", "של", "מצוה", "שנאמר", "(יחזקאל", "לז,", "ד)", "העצמות", "היבשות", "שמעו", "דבר", "ה'"]

abbrev image115 := ((words.drop 6).take 2,(words.drop 17).take 2)
abbrev dry115 (traces : Nat) := ¬ 0 < traces

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 0).take 4 = ["ר'", "ירמיה", "בר", "אבא"]) else
  if p = «ezekiel» then decide ((words.drop 14).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 0).take 8 = ["ר'", "ירמיה", "בר", "אבא", "אמר", "אלו", "בני", "אדם"] ∧
     (words.drop 14).take 5 = ["(יחזקאל", "לז,", "ד)", "העצמות", "היבשות"]) ∧
    (image115.1 = ["בני","אדם"] ∧ image115.2 = ["העצמות","היבשות"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 8).take 5 = ["שאין", "בהן", "לחלוחית", "של", "מצוה"]) ∧
    (dry115 n ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold dry115
  omega

end Talmud.DryBonesAndTheResidueOfAMitzvah
