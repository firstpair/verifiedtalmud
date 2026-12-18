import VerifiedTalmud.Catalog
/-! 45b:7–10. Count its stringencies: a fixed offering, one awareness, never permitted. It has none of them, so the inference would limit it, and the verse is needed. -/
namespace Talmud.ImpurityWithoutPermitter
open Catalog

def paragraph7 : List String := ["גמ׳", "ת\"ר", "יכול", "לא", "יהו", "חייבין", "משום", "טומאה", "אלא", "על", "דבר", "שיש", "לו", "מתירין", "בין", "לאדם", "בין", "למזבח"]
def paragraph8 : List String := ["ודין", "הוא", "ומה", "פיגול", "שהוא", "בקביעה", "ובידיעה", "אחת", "ולא", "הותר", "מכללו", "אין", "חייבין", "עליו", "אלא", "על", "דבר", "שיש", "לו", "מתירין", "בין", "לאדם", "בין", "למזבח"]
def paragraph9 : List String := ["טומאה", "שהיא", "בעולה", "ויורד", "ובשתי", "ידיעות", "והותרה", "מכללה", "אינו", "דין", "שאינו", "חייב", "אלא", "על", "דבר", "שיש", "לו", "מתירין", "בין", "לאדם", "בין", "למזבח"]
def paragraph10 : List String := ["ת\"ל", "(ויקרא", "כב,", "ב)", "אשר", "הם", "מקדישים", "לי"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev strict2252 (fixed oneAwareness neverPermitted : Bool) : Nat := (if fixed then 1 else 0) + (if oneAwareness then 1 else 0) + (if neverPermitted then 1 else 0)

theorem textualCase  :
    ((words.drop 20).take 9 = ["ומה", "פיגול", "שהוא", "בקביעה", "ובידיעה", "אחת", "ולא", "הותר", "מכללו"]) ∧
    (strict2252 true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 8 = ["טומאה", "שהיא", "בעולה", "ויורד", "ובשתי", "ידיעות", "והותרה", "מכללה"]) ∧
    (strict2252 false false false = 0 ∧ strict2252 false false false < strict2252 true true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpurityWithoutPermitter
