import VerifiedTalmud.Catalog
/-! 93b:10. Compare fixing the courtyard membership at the start of Shabbat with reassessing it during Shabbat. Joined means participation in the shared eruv. Both candidate rules agree about earlier arrivals. The question remains open in this fragment. -/
namespace Talmud.ResidentsArrivingDuringShabbat
open Catalog

def words : List String := ["בעי", "רב", "הושעיא", "דיורין", "הבאין", "בשבת", "מהו", "שיאסרו"]

abbrev bars (reevaluate arrivesDuring joined : Bool) := !joined && (!arrivesDuring || reevaluate)

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 1).take 2 = ["רב", "הושעיא"]) else
  false

theorem textualCase (d j : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 3).take 5 = ["דיורין", "הבאין", "בשבת", "מהו", "שיאסרו"]) ∧
    (bars true d j ≠ bars false d j ↔ d = true ∧ j = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases j <;> decide

theorem consequence (r j : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 0).take 6 = ["בעי", "רב", "הושעיא", "דיורין", "הבאין", "בשבת"]) ∧
    (bars r false j = !j ∧ bars r true false = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases j <;> decide

end Talmud.ResidentsArrivingDuringShabbat
