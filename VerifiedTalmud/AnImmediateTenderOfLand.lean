import VerifiedTalmud.Catalog
/-! 5a:1. On Rav Sheshet’s exemption, grant the question’s assumption that land counts as already tendered. Adding a separate land exclusion then cannot alter the oath test. The first response considers excavations. When altered land cannot be treated as tendered intact, the separate exclusion has independent effect. This is one answer to the question. -/
namespace Talmud.AnImmediateTenderOfLand
open Catalog

def words : List String := ["ולמאן", "דאמר", "הילך", "פטור", "אמאי", "איצטריך", "קרא", "למעוטי", "קרקע", "משבועה", "הא", "כל", "קרקע", "הילך", "הוא"]

def context4ap16 : List String := ["ורב", "ששת", "אמר", "הילך", "פטור", "מ\"ט", "כיון", "דאמר", "ליה", "הילך", "הני", "זוזי", "דקא", "מודי", "בגוייהו", "כמאן", "דנקיט", "להו", "מלוה", "דמי", "באינך", "חמשים", "הא", "לא", "מודי", "הלכך", "ליכא", "הודאת", "מקצת", "הטענה"]
def context5ap2 : List String := ["אמר", "לך", "איצטריך", "קרא", "היכא", "דחפר", "בה", "בורות", "שיחין", "ומערות"]
def blocked (immediate landExcluded : Bool) := immediate || landExcluded
def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context4ap16.drop 0).take 5 = ["ורב", "ששת", "אמר", "הילך", "פטור"]) else
  false

theorem textualCase (extra : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 4 = ["ולמאן", "דאמר", "הילך", "פטור"] ∧
     (words.drop 10).take 5 = ["הא", "כל", "קרקע", "הילך", "הוא"]) ∧
    (blocked true extra = blocked true false) := by
  refine ⟨by decide, ?_⟩
  cases extra <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 4).take 6 = ["אמאי", "איצטריך", "קרא", "למעוטי", "קרקע", "משבועה"]) ∧
    (((context5ap2.drop 5).take 5 = ["דחפר", "בה", "בורות", "שיחין", "ומערות"]) ∧ (blocked t true ≠ blocked t false ↔ t = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AnImmediateTenderOfLand
