import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11b:22–23. The verse joins burnt offerings and peace offerings, so each takes on the trait of the other: most sacred order and a fixed time. It is of the most sacred order but has no fixed time, so no song is recited over it. -/
namespace Talmud.SongOverFixedOfferings
open Catalog

def paragraph22 : List String := ["מאי", "הוה", "עלה", "ת\"ש", "דתני", "רב", "מרי", "בריה", "דרב", "כהנא", "(במדבר", "י,", "י)", "על", "עולותיכם", "ועל", "זבחי", "שלמיכם"]
def paragraph23 : List String := ["מה", "עולה", "קודש", "קדשים", "אף", "שלמים", "קודש", "קדשים", "ומה", "שלמים", "קבוע", "להם", "זמן", "אף", "עולה", "קבוע", "לה", "זמן:"]

def words : List String := paragraph22 ++ paragraph23
abbrev songRequired (mostSacred fixedTime : Bool) := mostSacred && fixedTime

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rav-kahana» then decide ((words.drop 5).take 5 = ["רב", "מרי", "בריה", "דרב", "כהנא"]) else
  false

theorem textualCase (m f : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 13).take 5 = ["על", "עולותיכם", "ועל", "זבחי", "שלמיכם"]) ∧
    (songRequired m f = true ↔ (m = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem consequence  :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 18).take 17 = ["מה", "עולה", "קודש", "קדשים", "אף", "שלמים", "קודש", "קדשים", "ומה", "שלמים", "קבוע", "להם", "זמן", "אף", "עולה", "קבוע", "לה"]) ∧
    (songRequired true false = false ∧ songRequired true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SongOverFixedOfferings
