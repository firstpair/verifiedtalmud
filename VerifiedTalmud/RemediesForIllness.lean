import VerifiedTalmud.Catalog
/-! 69b:1–2. White dog excrement. Lilith’s arrow. -/
namespace Talmud.RemediesForIllness
open Catalog

def paragraph1 : List String := ["וניטייפיה", "אתלת", "קלחי", "כרבא", "וניבחשיה", "בגווזא", "דמרמהין", "וכי", "בשיל", "גווזא", "במרמהין", "בשיל", "ליה", "כוליה", "ואי", "לא", "ליתי", "נפקי", "דכלבא", "חיורא", "וניגבול", "בנטפא", "וכמה", "דאפשר", "נפקא", "לא", "ניכול", "דמפריק"]
def paragraph2 : List String := ["לגירא", "ליתי", "גירא", "דלילתא", "וניפכיה", "ונשדי", "מיא", "עלויה", "ונשתי", "ואי", "לא", "ליתי", "ממיא", "דאישתי", "מינייהו", "כלבא", "בליליא", "וניזדהר", "מגילויא", "לגילויא", "אנפקא", "דחמרא", "חייא"]

def words : List String := paragraph1 ++ paragraph2
abbrev remedy4631 : Bool := true

theorem textualCase  :
    ((words.drop 16).take 4 = ["ליתי", "נפקי", "דכלבא", "חיורא"]) ∧
    (remedy4631 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 4 = ["לגירא", "ליתי", "גירא", "דלילתא"]) ∧
    (remedy4631 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RemediesForIllness
