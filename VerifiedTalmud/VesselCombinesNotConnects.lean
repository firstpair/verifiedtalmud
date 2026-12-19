import VerifiedTalmud.Catalog
/-! 24a:1–2. The flag says whether they touch. The vessel combines, even without touching. -/
namespace Talmud.VesselCombinesNotConnects
open Catalog

def paragraph1 : List String := ["והניחו", "בביסא", "ונגע", "טבול", "יום", "באחד", "מהן", "מהו", "כי", "תנן", "כלי", "מצרף", "מה", "שבתוכו", "לקדש", "ה\"מ", "היכא", "דנגעי", "בהדדי", "אבל", "היכא", "דלא", "נגעי", "בהדדי", "לא", "או", "דילמא", "ל\"ש"]
def paragraph2 : List String := ["אמר", "להו", "איהו", "מי", "תנן", "כלי", "מחבר", "כלי", "מצרף", "תנן", "כל", "דהו", "הושיט", "אחד", "לביניהן", "מהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev combines3482 (touching : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 19).take 6 = ["אבל", "היכא", "דלא", "נגעי", "בהדדי", "לא"]) ∧
    (combines3482 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 7 = ["מי", "תנן", "כלי", "מחבר", "כלי", "מצרף", "תנן"]) ∧
    (combines3482 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselCombinesNotConnects
