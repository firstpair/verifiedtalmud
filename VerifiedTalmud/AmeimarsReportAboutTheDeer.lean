import VerifiedTalmud.Catalog
/-! 39b:12. Use the aligned time qualification. Limit alternatives to prior capture, festival capture or no capture. No later narrative is assumed. The negative statement leaves a counterexample to that inference. -/
namespace Talmud.AmeimarsReportAboutTheDeer
open Catalog

def words : List String := ["אמר", "רב", "אשי", "לדידי", "אמר", "לי", "אמימר", "ההוא", "בר", "טביא", "לאו", "איתצודי", "איתציד"]

inductive Timing where | earlier | festival | never deriving DecidableEq
abbrev consistent (t : Timing) := t ≠ .festival

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «amemar» then decide ((words.drop 4).take 3 = ["אמר", "לי", "אמימר"]) else
  false

theorem textualCase (t : Timing) :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 3).take 4 = ["לדידי", "אמר", "לי", "אמימר"] ∧
     (words.drop 7).take 6 = ["ההוא", "בר", "טביא", "לאו", "איתצודי", "איתציד"]) ∧
    (consistent t ↔ t = .earlier ∨ t = .never) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 10).take 3 = ["לאו", "איתצודי", "איתציד"]) ∧
    (¬ (∀ t, consistent t → t = .earlier)) := by
  refine ⟨by decide, ?_⟩
  intro h; have bad := h .never (by decide); contradiction

end Talmud.AmeimarsReportAboutTheDeer
