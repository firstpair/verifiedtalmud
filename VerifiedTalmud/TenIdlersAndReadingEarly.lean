import VerifiedTalmud.Catalog
/-! 5a:8–9. The first flag says there are ten idlers, the second that they sit in the synagogue. Both are required. The first flag says the reading is on its own day, the second that, if moved, it was moved earlier rather than later. “It shall not pass” forbids postponing, so a reading off its day is valid only when advanced. -/
namespace Talmud.TenIdlersAndReadingEarly
open Catalog

def paragraph8 : List String := ["גמ׳", "תנא", "עשרה", "בטלנין", "שבבית", "הכנסת:"]
def paragraph9 : List String := ["באלו", "אמרו", "מקדימין", "ולא", "מאחרין:", "מ\"ט", "אמר", "רבי", "אבא", "אמר", "שמואל", "אמר", "קרא", "ולא", "יעבור"]

def words : List String := paragraph8 ++ paragraph9
abbrev largeCity (tenIdlers inSynagogue : Bool) := tenIdlers && inSynagogue
abbrev megillaDayValid (onItsDay earlier : Bool) := onItsDay || earlier

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 12).take 5 = ["אמר", "רבי", "אבא", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 4 = ["אמר", "שמואל", "אמר", "קרא"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 4 = ["תנא", "עשרה", "בטלנין", "שבבית"]) ∧
    (largeCity t s = true ↔ t = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (d e : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 4 = ["אמר", "קרא", "ולא", "יעבור"]) ∧
    (megillaDayValid d e = true ↔ d = true ∨ e = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> decide

end Talmud.TenIdlersAndReadingEarly
