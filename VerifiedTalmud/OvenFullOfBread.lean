import VerifiedTalmud.Catalog
/-! 25a:1–2. Out of shame. The oven full of bread. -/
namespace Talmud.OvenFullOfBread
open Catalog

def paragraph1 : List String := ["משום", "כיסופא", "הוה", "לה", "הך", "שיבבתא", "בישתא", "אמרה", "מכדי", "ידענא", "דלית", "להו", "ולא", "מידי", "מאי", "כולי", "האי", "אזלא", "וטרפא", "אבבא", "איכספא", "ועיילא", "לאינדרונא"]
def paragraph2 : List String := ["איתעביד", "לה", "ניסא", "דחזיא", "לתנורא", "מלא", "לחמא", "ואגנא", "מלא", "לישא", "אמרה", "לה", "פלניתא", "פלניתא", "אייתי", "מסא", "דקא", "חריך", "לחמיך", "אמרה", "לה", "אף", "אנא", "להכי", "עיילי", "תנא", "אף", "היא", "להביא", "מרדה", "נכנסה", "מפני", "שמלומדת", "בנסים"]

def words : List String := paragraph1 ++ paragraph2
abbrev miracle3752 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["משום", "כיסופא"]) ∧
    (miracle3752 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 7 = ["איתעביד", "לה", "ניסא", "דחזיא", "לתנורא", "מלא", "לחמא"]) ∧
    (miracle3752 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OvenFullOfBread
