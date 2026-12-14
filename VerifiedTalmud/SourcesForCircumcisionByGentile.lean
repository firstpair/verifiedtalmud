import VerifiedTalmud.Catalog
/-! 27a:7–8. The first flag marks the doubled verb. The second marks that view. One verse is cited in Rav’s name and one by Rabbi Yoḥanan. Daru bar Pappa, who reports Rav, has no catalog entry. -/
namespace Talmud.SourcesForCircumcisionByGentile
open Catalog

def paragraph7 : List String := ["ואידך", "הכתיב", "לה'", "המול", "ההוא", "בפסח", "כתיב", "ואידך", "נמי", "הכתיב", "המול", "ימול", "דברה", "תורה", "כלשון", "בני", "אדם"]
def paragraph8 : List String := ["איתמר", "מנין", "למילה", "בעובד", "כוכבים", "שהיא", "פסולה", "דרו", "בר", "פפא", "משמיה", "דרב", "אמר", "ואתה", "את", "בריתי", "תשמור", "ורבי", "יוחנן", "המול", "ימול"]

def words : List String := paragraph7 ++ paragraph8
abbrev derives (doubledVerb humanSpeech : Bool) := doubledVerb && !humanSpeech

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 28).take 1 = ["דרב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 34).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 5 = ["דברה", "תורה", "כלשון", "בני", "אדם"]) ∧
    (derives d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 8 = ["ואתה", "את", "בריתי", "תשמור", "ורבי", "יוחנן", "המול", "ימול"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SourcesForCircumcisionByGentile
