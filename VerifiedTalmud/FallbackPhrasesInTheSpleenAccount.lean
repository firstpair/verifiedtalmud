import VerifiedTalmud.Catalog
/-! 69b:10–12. Track the opening word of the repeated fallback formula in these paragraphs. This is a textual count only. Count the four occurrences before the narrative shift. No claim of efficacy is modeled. -/
namespace Talmud.FallbackPhrasesInTheSpleenAccount
open Catalog

def paragraph10 : List String := ["לטחלא", "ליתי", "שב", "ביני", "דמיא", "ונייבשינהו", "בטולא", "וכל", "יומא", "נישתי", "תרתי", "ותלתא", "בחמרא", "ואי", "לא", "ליתי", "טחלא", "דציפרתא", "דלא", "איפתח", "ונטחיא", "בתנורא", "ונוקי", "להדיה", "ונימא", "כי", "היכי", "דיביש", "האי", "טחלא", "נייבש", "טחליא", "דפלוני", "בר", "פלוניתא"]
def paragraph11 : List String := ["ואי", "לא", "ניטחייה", "ביני", "אורבי", "דביתא", "חדתא", "ונימא", "הכי", "ואי", "לא", "ליבקי", "שכבא", "דשכיב", "בשבתא", "ונישקליה", "לידיה", "ונותבה", "אטחליה", "ונימא", "כי", "היכי", "דיביש", "הא", "ידא", "נייבש", "טחליא", "דפלוני", "בר", "פלוניתא"]
def paragraph12 : List String := ["ואי", "לא", "ניתי", "ביניתא", "וניטווייה", "בי", "נפחא", "וניכליה", "במיא", "דבי", "נפחא", "ונישתי", "ממיא", "דבי", "נפחא", "ההיא", "עיזא", "דהות", "שתיא", "מיא", "דבי", "נפחא", "אישתחיט", "ולא", "אישתכח", "לה", "טחלא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev fallbackCount (p : List String) := p.count "ואי"
abbrev alternatives := [paragraph10,paragraph11,paragraph12].map fallbackCount

theorem textualCase  :
    ((words.drop 0).take 1 = ["לטחלא"] ∧
     (words.drop 13).take 4 = ["ואי", "לא", "ליתי", "טחלא"] ∧
     (words.drop 35).take 3 = ["ואי", "לא", "ניטחייה"] ∧
     (words.drop 44).take 3 = ["ואי", "לא", "ליבקי"]) ∧
    (alternatives = [1,2,1]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 65).take 4 = ["ואי", "לא", "ניתי", "ביניתא"] ∧
     (words.drop 80).take 2 = ["ההיא", "עיזא"]) ∧
    (alternatives.sum = 4 ∧ fallbackCount paragraph11 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FallbackPhrasesInTheSpleenAccount
