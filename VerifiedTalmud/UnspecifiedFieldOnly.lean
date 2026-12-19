import VerifiedTalmud.Catalog
/-! 48b:1–4. The flag says whether unspecified. Valid. -/
namespace Talmud.UnspecifiedFieldOnly
open Catalog

def paragraph1 : List String := ["בשדה", "סתם", "אבל", "בשדה", "זו", "לא"]
def paragraph2 : List String := ["ובשדה", "זו", "נמי", "לא", "אמרן", "אלא", "דלא", "ארצי", "זוזי", "אבל", "ארצי", "זוזי", "לא"]
def paragraph3 : List String := ["ולא", "אמרן", "אלא", "דלא", "הוה", "לאישתמוטי", "אבל", "הוה", "ליה", "לאישתמוטי", "לא"]
def paragraph4 : List String := ["והלכתא", "בכולהו", "דהוו", "זביניה", "זביני", "ואפילו", "בשדה", "זו", "דהא", "אשה", "כשדה", "זו", "דמיא", "ואמר", "אמימר", "תליוה", "וקדיש", "קדושיו", "קדושין"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev valid5528 (unspecified : Bool) : Bool := !unspecified

theorem textualCase  :
    ((words.drop 0).take 2 = ["בשדה", "סתם"]) ∧
    (valid5528 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["אבל", "ארצי", "זוזי", "לא"]) ∧
    (valid5528 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnspecifiedFieldOnly
