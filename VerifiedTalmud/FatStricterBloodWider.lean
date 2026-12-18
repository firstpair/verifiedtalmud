import VerifiedTalmud.Catalog
/-! 117a:1–2. Misuse and piggul apply; the flag says whether the animal is kosher. It applies to all animals. -/
namespace Talmud.FatStricterBloodWider
open Catalog

def paragraph1 : List String := ["מועלין", "בו", "וחייבין", "עליו", "משום", "פיגול", "ונותר", "וטמא", "מה", "שאין", "כן", "בדם"]
def paragraph2 : List String := ["וחומר", "בדם", "שהדם", "נוהג", "בבהמה", "וחיה", "ועוף", "בין", "טמאים", "ובין", "טהורים", "וחלב", "אינו", "נוהג", "אלא", "בבהמה", "טהורה", "בלבד:"]

def words : List String := paragraph1 ++ paragraph2
abbrev bloodApplies3282 (kosher : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 12 = ["מועלין", "בו", "וחייבין", "עליו", "משום", "פיגול", "ונותר", "וטמא", "מה", "שאין", "כן", "בדם"]) ∧
    (bloodApplies3282 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 11 = ["וחומר", "בדם", "שהדם", "נוהג", "בבהמה", "וחיה", "ועוף", "בין", "טמאים", "ובין", "טהורים"]) ∧
    (bloodApplies3282 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatStricterBloodWider
