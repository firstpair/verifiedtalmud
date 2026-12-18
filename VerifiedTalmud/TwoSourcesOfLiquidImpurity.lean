import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 17b:12. Rav Yehuda reports Shmuel’s retraction reading for Rabbi Yehuda at 17b:11. Ravina instead distinguishes hands from a creeping animal. The second flag indicates contact inside. Hold the vessel and liquid contact fixed. Compare the consequences of inside and outside contact for the two sources in Ravina’s explanation. -/
namespace Talmud.TwoSourcesOfLiquidImpurity
open Catalog

def words : List String := ["רבינא", "אמר", "לעולם", "לא", "הדר", "הא", "במשקין", "הבאין", "מחמת", "ידים", "הא", "במשקין", "הבאין", "מחמת", "שרץ"]

def context17bp12 : List String := ["רבינא", "אמר", "לעולם", "לא", "הדר", "הא", "במשקין", "הבאין", "מחמת", "ידים", "הא", "במשקין", "הבאין", "מחמת", "שרץ"]
def context17bp11 : List String := ["ואי", "סלקא", "דעתך", "טומאת", "משקין", "לטמא", "כלים", "דאורייתא", "מה", "לי", "נטמא", "מחמת", "משקין", "מה", "לי", "נטמא", "מחמת", "שרץ", "אמר", "רב", "יהודה", "אמר", "שמואל", "חזר", "בו", "ר'", "יהודה"]
abbrev spreads2079 (hands inner : Bool) := !hands || inner
def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((context17bp12.drop 0).take 1 = ["רבינא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context17bp11.drop 19).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context17bp11.drop 22).take 1 = ["שמואל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context17bp11.drop 25).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["רבינא", "אמר", "לעולם", "לא", "הדר"] ∧
     (words.drop 5).take 10 = ["הא", "במשקין", "הבאין", "מחמת", "ידים", "הא", "במשקין", "הבאין", "מחמת", "שרץ"]) ∧
    (spreads2079 true i ≠ spreads2079 false i ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (h : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 10 = ["הא", "במשקין", "הבאין", "מחמת", "ידים", "הא", "במשקין", "הבאין", "מחמת", "שרץ"]) ∧
    (spreads2079 h true ≠ spreads2079 h false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TwoSourcesOfLiquidImpurity
