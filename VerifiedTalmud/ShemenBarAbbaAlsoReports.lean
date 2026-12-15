import VerifiedTalmud.Catalog
/-! 8b:18. Rav Shemen bar Abba reports it from Rabbi Yoḥanan: two links. An amoraic report that supports the conclusion just reached. The first flag is that it was also stated; the second that it gives the same ruling. -/
namespace Talmud.ShemenBarAbbaAlsoReports
open Catalog

def words : List String := ["איתמר", "נמי", "אמר", "רב", "שמן", "בר", "אבא", "אמר", "רבי", "יוחנן"]

abbrev chainLength (links : List String) : Nat := links.length
abbrev supports (alsoStated sameRuling : Bool) : Bool := alsoStated && sameRuling

def inPassage (p : Person) : Bool :=
  if p = «rav-shemen-bar-abba» then decide ((words.drop 3).take 4 = ["רב", "שמן", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-shemen-bar-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 8 = ["אמר", "רב", "שמן", "בר", "אבא", "אמר", "רבי", "יוחנן"]) ∧
    (chainLength ["Rav Shemen bar Abba", "Rabbi Yochanan"] = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-shemen-bar-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 2 = ["איתמר", "נמי"]) ∧
    (supports true true = true ∧ supports a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ShemenBarAbbaAlsoReports
