import VerifiedTalmud.Catalog
/-! 41a:16–17. The flags mark half-roasted and boiled meat. Fully raw meat has neither flag. Permission follows roasting alone. The baraita places raw meat outside the punished cases but still outside the permission. -/
namespace Talmud.RawPaschalMeat
open Catalog

def paragraph16 : List String := ["תנו", "רבנן", "יכול", "אכל", "כזית", "חי", "יהא", "חייב", "תלמוד", "לומר", "אל", "תאכלו", "ממנו", "נא", "ובשל", "מבושל", "נא", "ובשל", "אמרתי", "לך", "ולא", "חי"]
def paragraph17 : List String := ["יכול", "יהא", "מותר", "תלמוד", "לומר", "(שמות", "יב,", "ט)", "כי", "אם", "צלי", "אש", "היכי", "דמי", "נא", "אמר", "רב", "כדאמרי", "פרסאי", "אברנים"]

def words : List String := paragraph16 ++ paragraph17
abbrev liableRaw (na boiled : Bool) := na || boiled
abbrev allowed (roasted : Bool) := roasted

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 37).take 3 = ["אמר", "רב", "כדאמרי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 16).take 6 = ["נא", "ובשל", "אמרתי", "לך", "ולא", "חי"]) ∧
    (liableRaw false false = false ∧ (liableRaw a b = true ↔ a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (r a b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 22).take 3 = ["יכול", "יהא", "מותר"] ∧
     (words.drop 30).take 4 = ["כי", "אם", "צלי", "אש"]) ∧
    ((allowed r = false ∧ liableRaw a b = false) ↔ (r = false ∧ a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> cases b <;> decide

end Talmud.RawPaschalMeat
