import VerifiedTalmud.Catalog
/-! 90b:19. Rabbi Yishmael and Rabbi Akiva each use the rest of the verse for their own derivation, so both need a use for “his iniquity is upon him”. The flags mark that he sinned and that he repented. Excision applies only while the iniquity remains upon him, so repentance removes it. -/
namespace Talmud.ExcisedOnlyWhileIniquityRemains
open Catalog

def words : List String := ["בין", "ר'", "ישמעאל", "ובין", "ר\"ע", "עונה", "בה", "מאי", "עבדי", "ביה", "לכדתניא", "יכול", "אפילו", "עשה", "תשובה", "ת\"ל", "עונה", "בה", "לא", "אמרתי", "אלא", "בזמן", "שעונה", "בה"]

abbrev excised (sinned repented : Bool) : Bool := sinned && !repented
abbrev firstTanna : Person := «rabbi-yishmael-b-elisha»
abbrev secondTanna : Person := «rabbi-akiva»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["ר'", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 4).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 10 = ["בין", "ר'", "ישמעאל", "ובין", "ר\"ע", "עונה", "בה", "מאי", "עבדי", "ביה"]) ∧
    (firstTanna = «rabbi-yishmael-b-elisha» ∧ secondTanna = «rabbi-akiva» ∧ firstTanna ≠ secondTanna) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 18).take 6 = ["לא", "אמרתי", "אלא", "בזמן", "שעונה", "בה"]) ∧
    (excised true r = !r ∧ excised false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ExcisedOnlyWhileIniquityRemains
