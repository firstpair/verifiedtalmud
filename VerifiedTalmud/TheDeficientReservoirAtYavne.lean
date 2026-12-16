import VerifiedTalmud.Catalog
/-! 66b:1. Use whole se’a for illustration and the forty-se’a minimum in the gloss. The report supplies a strict shortfall without specifying its size. Even assuming the level never rose, both a previously sufficient quantity and an already deficient one are numerically possible. The presumption is distinct from an earlier measurement. -/
namespace Talmud.TheDeficientReservoirAtYavne
open Catalog

def words : List String := ["מנא", "אמינא", "לה", "דתנן", "אמר", "ר'", "שמעון", "מעשה", "במגורה", "של", "דסקים", "ביבנה", "שהיתה", "עומדת", "בחזקת", "שלימה", "ומדדו", "ונמצאת", "חסירה"]

abbrev full175 (amount : Nat) := 40 ≤ amount

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 1 = ["שמעון"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 8 = ["אמר", "ר'", "שמעון", "מעשה", "במגורה", "של", "דסקים", "ביבנה"] ∧
     (words.drop 12).take 7 = ["שהיתה", "עומדת", "בחזקת", "שלימה", "ומדדו", "ונמצאת", "חסירה"]) ∧
    (¬ full175 n ↔ 0 < 40-n) := by
  refine ⟨by decide, ?_⟩
  unfold full175
  omega

theorem consequence (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 5 = ["בחזקת", "שלימה", "ומדדו", "ונמצאת", "חסירה"]) ∧
    (¬ full175 n → (n ≤ 40 ∧ full175 40) ∧ (n ≤ n ∧ ¬ full175 n)) := by
  refine ⟨by decide, ?_⟩
  unfold full175
  omega

end Talmud.TheDeficientReservoirAtYavne
