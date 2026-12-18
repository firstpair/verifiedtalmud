import VerifiedTalmud.Catalog
/-! 7a:3. The flag says whether the grain field adjoins an orchard. Even the usual manner, lest the pests destroy the trees. -/
namespace Talmud.TrappingMolesNearTrees
open Catalog

def words : List String := ["תניא", "(ר\"ש", "בן", "אלעזר)", "אומר", "כשאמרו", "משדה", "לבן", "שלא", "כדרכו", "לא", "אמרו", "אלא", "בשדה", "לבן", "הסמוכה", "לעיר", "אבל", "בשדה", "לבן", "הסמוכה", "לשדה", "האילן", "אפילו", "כדרכו", "שמא", "יצאו", "משדה", "הלבן", "ויחריבו", "את", "האילנות:"]

abbrev usualAllowed2369 (nearTrees : Bool) : Bool := nearTrees

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 1).take 4 = ["(ר\"ש", "בן", "אלעזר)", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 10).take 7 = ["לא", "אמרו", "אלא", "בשדה", "לבן", "הסמוכה", "לעיר"]) ∧
    (usualAllowed2369 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 17).take 8 = ["אבל", "בשדה", "לבן", "הסמוכה", "לשדה", "האילן", "אפילו", "כדרכו"]) ∧
    (usualAllowed2369 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TrappingMolesNearTrees
