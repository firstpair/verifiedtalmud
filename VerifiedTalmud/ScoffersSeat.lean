import VerifiedTalmud.Catalog
/-! 41a:1–3. Scoffers. Himself or agent. -/
namespace Talmud.ScoffersSeat
open Catalog

def paragraph1 : List String := ["לא", "עלתה", "בידו", "אלא", "רגזנותא", "ולאדם", "טוב", "מטעימים", "אותו", "מפרי", "מעשיו", "וכל", "שאינו", "לא", "במקרא", "ולא", "במשנה", "ולא", "בדרך", "ארץ", "דור", "הנאה", "ממנו", "שנאמר", "(תהלים", "א,", "א)", "ובמושב", "לצים", "לא", "ישב", "מושבו", "מושב", "לצים"]
def paragraph2 : List String := ["הדרן", "עלך", "האשה", "נקנית"]
def paragraph3 : List String := ["מתני׳", "האיש", "מקדש", "בו", "ובשלוחו", "האשה", "מתקדשת", "בה", "ובשלוחה", "האיש", "מקדש", "את", "בתו", "כשהיא", "נערה", "בו", "ובשלוחו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev agent5311 : Bool := true

theorem textualCase  :
    ((words.drop 27).take 4 = ["ובמושב", "לצים", "לא", "ישב"]) ∧
    (agent5311 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 4 = ["האיש", "מקדש", "בו", "ובשלוחו"]) ∧
    (agent5311 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScoffersSeat
