import VerifiedTalmud.Catalog
/-! 118b:1. The evil eye has no dominion over Joseph’s seed. The first flag says they are envied, the second that they are Joseph’s descendants. Read not alei ayin but olei ayin, those who rise above the eye. The first flag says they are Joseph’s seed, the second that the verse is read this way. -/
namespace Talmud.AboveTheEvilEye
open Catalog

def words : List String := ["אמרו", "ליה", "אנן", "מזרעא", "דיוסף", "דלא", "שלטא", "ביה", "עינא", "בישא", "דכתיב", "(בראשית", "מט,", "כב)", "בן", "פורת", "יוסף", "בן", "פורת", "עלי", "עין", "ואמר", "רבי", "אבהו", "אל", "תקרי", "עלי", "עין", "אלא", "עולי", "עין"]

abbrev evilEyeRules (envied josephsSeed : Bool) : Bool := envied && !josephsSeed
abbrev risesAbove (josephsSeed readAsOlei : Bool) : Bool := josephsSeed && readAsOlei

def inPassage (p : Person) : Bool :=
  if p = «joseph» then decide ((words.drop 3).take 2 = ["מזרעא", "דיוסף"]) else
  if p = «rabbi-abahu» then decide ((words.drop 21).take 3 = ["ואמר", "רבי", "אבהו"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «joseph» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 2).take 8 = ["אנן", "מזרעא", "דיוסף", "דלא", "שלטא", "ביה", "עינא", "בישא"]) ∧
    (evilEyeRules e true = false ∧ evilEyeRules true false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «joseph» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 24).take 7 = ["אל", "תקרי", "עלי", "עין", "אלא", "עולי", "עין"]) ∧
    (risesAbove true true = true ∧ risesAbove false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AboveTheEvilEye
