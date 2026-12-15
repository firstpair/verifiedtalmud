import VerifiedTalmud.Catalog
/-! 103a:4–5. The flag marks the view that a living animal stands for its limbs. Abaye explains that then the tereifa and limb prohibitions arrive together, so both apply. If the animal does not stand for its limbs, the limb prohibition comes later and does not take effect on the existing tereifa prohibition, so only one applies. -/
namespace Talmud.LimbAndTereifaTogether
open Catalog

def paragraph4 : List String := ["בבהמה", "אחת", "במאי", "פליגי", "אמר", "אביי", "כגון", "שנטרפה", "עם", "יציאת", "רובה", "מ\"ס", "בהמה", "בחייה", "לאברים", "עומדת", "ואיסור", "טרפה", "ואיסור", "אבר", "בהדי", "הדדי", "קאתו"]
def paragraph5 : List String := ["ומ\"ס", "בהמה", "בחייה", "לאו", "לאברים", "עומדת", "ולא", "אתי", "איסור", "אבר", "חייל", "אאיסור", "טרפה"]

def words : List String := paragraph4 ++ paragraph5
abbrev prohibitions (standsForLimbs : Bool) : Nat := if standsForLimbs then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 16).take 7 = ["ואיסור", "טרפה", "ואיסור", "אבר", "בהדי", "הדדי", "קאתו"]) ∧
    (prohibitions true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 29).take 7 = ["ולא", "אתי", "איסור", "אבר", "חייל", "אאיסור", "טרפה"]) ∧
    (prohibitions false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LimbAndTereifaTogether
