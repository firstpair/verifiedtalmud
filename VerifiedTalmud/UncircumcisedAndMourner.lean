import VerifiedTalmud.Catalog
/-! 84a:1–2. The uncircumcised; the flags say whether the priest is an acute mourner and whether he leaves. Another priest who stays would profane. -/
namespace Talmud.UncircumcisedAndMourner
open Catalog

def paragraph1 : List String := ["וערל", "בשר", "לא", "יבא", "אל", "מקדשי", "(לשרתני)"]
def paragraph2 : List String := ["אונן", "מנלן", "דכתיב", "(ויקרא", "כא,", "יב)", "ומן", "המקדש", "לא", "יצא", "ולא", "יחלל", "את", "מקדש", "אלהיו", "הא", "אחר", "שלא", "יצא", "חילל"]

def words : List String := paragraph1 ++ paragraph2
abbrev profanes2639 (mourner leaves : Bool) : Bool := mourner && !leaves

theorem textualCase  :
    ((words.drop 0).take 6 = ["וערל", "בשר", "לא", "יבא", "אל", "מקדשי"]) ∧
    (profanes2639 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 14 = ["ומן", "המקדש", "לא", "יצא", "ולא", "יחלל", "את", "מקדש", "אלהיו", "הא", "אחר", "שלא", "יצא", "חילל"]) ∧
    (profanes2639 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UncircumcisedAndMourner
