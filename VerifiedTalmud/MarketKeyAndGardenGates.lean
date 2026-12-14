import VerifiedTalmud.Catalog
/-! 101b:1–2. A true flag selects Rabbi Yose, who says it was the wool dealers’ market, against the poulterers’ market of the first report. The flags mark a gatehouse on the inside and on the outside. Each side is permitted exactly when it has one. -/
namespace Talmud.MarketKeyAndGardenGates
open Catalog

def paragraph1 : List String := ["אלא", "אם", "כן", "עשה", "מחיצה", "גבוהה", "עשרה", "טפחים", "דברי", "רבי", "מאיר", "אמרו", "לו", "מעשה", "בשוק", "של", "פטמים", "שהיה", "בירושלים", "שהיו", "נועלין", "ומניחין", "את", "המפתח", "בחלון", "שעל", "גבי", "הפתח", "רבי", "יוסי", "אומר", "שוק", "של", "צמרים", "היה:"]
def paragraph2 : List String := ["תנו", "רבנן", "פתחי", "שערי", "גינה", "בזמן", "שיש", "להן", "בית", "שער", "מבפנים", "פותח", "ונועל", "מבפנים", "מבחוץ", "פותח", "ונועל", "מבחוץ", "מכאן", "ומכאן", "פותח", "ונועל", "כאן", "וכאן", "אין", "להן", "לא", "לכאן", "ולא", "לכאן", "אסורין", "כאן", "וכאן"]

def words : List String := paragraph1 ++ paragraph2
abbrev woolMarket (yose : Bool) := yose
abbrev mayLock (inside outside : Bool) : Bool × Bool := (inside, outside)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 1 = ["מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 29).take 1 = ["יוסי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 15).take 2 = ["של", "פטמים"] ∧
     (words.drop 31).take 4 = ["שוק", "של", "צמרים", "היה:"]) ∧
    (woolMarket a ≠ woolMarket b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (i o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 59).take 9 = ["אין", "להן", "לא", "לכאן", "ולא", "לכאן", "אסורין", "כאן", "וכאן"]) ∧
    (mayLock i o = (false, false) ↔ i = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

end Talmud.MarketKeyAndGardenGates
