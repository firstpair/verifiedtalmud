import VerifiedTalmud.Catalog
/-! 21b:6. The alternative answer treats the sukka as permanent and the bed as temporary. The test tracks applicability of this argument alone. Other combinations remain open. -/
namespace Talmud.TemporaryBedWithinAFixedSukka
open Catalog

def words : List String := ["ואי", "בעית", "אימא", "ר'", "יהודה", "לטעמיה", "דאמר", "סוכה", "דירת", "קבע", "בעינן", "והוה", "ליה", "מטה", "דירת", "עראי", "וסוכה", "אהל", "קבע", "ולא", "אתי", "אהל", "עראי", "ומבטל", "אהל", "קבע"]

abbrev survives365 (fixed temporaryInner : Bool) := fixed && temporaryInner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["סוכה", "דירת", "קבע", "בעינן"] ∧
     (words.drop 11).take 5 = ["והוה", "ליה", "מטה", "דירת", "עראי"]) ∧
    (survives365 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 7 = ["ולא", "אתי", "אהל", "עראי", "ומבטל", "אהל", "קבע"]) ∧
    (survives365 a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TemporaryBedWithinAFixedSukka
