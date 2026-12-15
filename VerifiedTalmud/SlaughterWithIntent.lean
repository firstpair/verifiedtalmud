import VerifiedTalmud.Catalog
/-! 47a:1–2. The first flag marks intent to slaughter, the second slaughter for the sake of the kind of offering. One acting unawares disqualifies it. “That you may be accepted you shall sacrifice it”: slaughter with your intent. -/
namespace Talmud.SlaughterWithIntent
open Catalog

def paragraph1 : List String := ["מנין", "למתעסק", "בקדשים", "שהוא", "פסול", "שנאמר", "(ויקרא", "א,", "ה)", "ושחט", "את", "בן", "הבקר", "לפני", "ה'", "עד", "שתהא", "שחיטה", "לשם", "בן", "בקר"]
def paragraph2 : List String := ["א\"ל", "זו", "בידינו", "היא", "לעכב", "מנין", "א\"ל", "(ויקרא", "יט,", "ה)", "לרצונכם", "תזבחהו", "לדעתכם", "זביחו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev validSlaughter (intended forItsKind : Bool) : Bool := intended && forItsKind

theorem textualCase (k : Bool) :
    ((words.drop 0).take 5 = ["מנין", "למתעסק", "בקדשים", "שהוא", "פסול"]) ∧
    (validSlaughter false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    ((words.drop 31).take 3 = ["לרצונכם", "תזבחהו", "לדעתכם"]) ∧
    (validSlaughter true true = true ∧ validSlaughter true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughterWithIntent
