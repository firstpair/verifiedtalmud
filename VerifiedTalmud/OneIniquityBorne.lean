import VerifiedTalmud.Catalog
/-! 9b:8–9. “Iniquity” means it bears one, not two. “It bears iniquity”: only it, and no other; the first flag marks its own category, the second the other. -/
namespace Talmud.OneIniquityBorne
open Catalog

def paragraph8 : List String := ["מכדי", "מיגמר", "גמרי", "מהדדי", "נכפר", "דר\"ח", "אדידיה", "ואדציץ", "נפקא", "מינה", "להיכא", "דנשבר", "הציץ", "אמר", "קרא", "עון", "עון", "אחד", "הוא", "נושא", "ואין", "נושא", "ב'", "עונות"]
def paragraph9 : List String := ["ונכפר", "ציץ", "אדידיה", "ואדר\"ח", "נפקא", "מינה", "לטומאה", "דאירעה", "בין", "זה", "לזה", "אמר", "קרא", "אותה", "אותה", "נושא", "עון", "ואין", "אחרת", "נושא", "עון"]

def words : List String := paragraph8 ++ paragraph9
abbrev bears (iniquities : Nat) : Bool := iniquities == 1
abbrev atonesFor (ownCategory otherCategory : Bool) := ownCategory && !otherCategory

theorem textualCase  :
    ((words.drop 16).take 4 = ["עון", "אחד", "הוא", "נושא"]) ∧
    (bears 1 = true ∧ bears 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    ((words.drop 38).take 7 = ["אותה", "נושא", "עון", "ואין", "אחרת", "נושא", "עון"]) ∧
    (atonesFor true o = !o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.OneIniquityBorne
