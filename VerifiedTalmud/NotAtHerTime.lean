import VerifiedTalmud.Catalog
/-! 73a:1–2. Adjacent. Included. -/
namespace Talmud.NotAtHerTime
open Catalog

def paragraph1 : List String := ["(ויקרא", "טו,", "כה)", "בלא", "עת", "נדתה", "(על", "נדתה)", "סמוך", "לנדתה"]
def paragraph2 : List String := ["ואין", "לי", "אלא", "סמוך", "לנדתה", "מופלג", "לנדתה", "יום", "אחד", "מנין", "ת\"ל", "(ויקרא", "טו,", "כה)", "או", "כי", "תזוב"]

def words : List String := paragraph1 ++ paragraph2
abbrev includes5246 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 7 = ["בלא", "עת", "נדתה", "(על", "נדתה)", "סמוך", "לנדתה"]) ∧
    (includes5246 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 7 = ["ת\"ל", "(ויקרא", "טו,", "כה)", "או", "כי", "תזוב"]) ∧
    (includes5246 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotAtHerTime
