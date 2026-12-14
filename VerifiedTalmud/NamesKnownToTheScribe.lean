import VerifiedTalmud.Catalog
/-! 167b:9–10. The first flag marks another woman with the same name, the second that her husband’s name is known to the scribe; without that, she might give it to a man who is not her husband. The first flag marks the man’s name known to the scribe, the second the woman’s; both must be known before the scribe writes. -/
namespace Talmud.NamesKnownToTheScribe
open Catalog

def paragraph9 : List String := ["וזמנין", "אזלא", "כתבה", "אשה", "שובר", "ויהבה", "לגברא", "דלאו", "דילה"]
def paragraph10 : List String := ["אמר", "להו", "אביי", "הכי", "אמר", "רב", "שם", "האיש", "בגט", "והוא", "הדין", "לשם", "האשה", "שם", "האשה", "בשובר", "והוא", "הדין", "לשם", "האיש"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayWrite (manKnown womanKnown : Bool) := manKnown && womanKnown
abbrev riskOfMisuse (sameName knownToScribe : Bool) := sameName && !knownToScribe

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 3 = ["אמר", "להו", "אביי"]) else
  if p = «rav» then decide ((words.drop 12).take 3 = ["הכי", "אמר", "רב"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 9 = ["וזמנין", "אזלא", "כתבה", "אשה", "שובר", "ויהבה", "לגברא", "דלאו", "דילה"]) ∧
    (riskOfMisuse true k = !k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 7 = ["שם", "האיש", "בגט", "והוא", "הדין", "לשם", "האשה"]) ∧
    (mayWrite true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.NamesKnownToTheScribe
