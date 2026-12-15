import VerifiedTalmud.Catalog
/-! 92a:18. Compare the live goat with communal goats for idolatry. The aligned explanation supplies Rabbi Shimon’s inclusion of both. Aaron represents the High Priest. Separate the requirement of hands from the specific requirement of Aaron. -/
namespace Talmud.WhatTheLiveGoatSpecifies
open Catalog

def words : List String := ["ורמינהו", "החי", "החי", "טעון", "סמיכה", "ואין", "שעירי", "עבודת", "כוכבים", "טעונין", "סמיכה", "דברי", "ר'", "יהודה", "ר'", "שמעון", "אומר", "חי", "טעון", "סמיכה", "באהרן"]

abbrev hands (shimon live : Bool) := live || shimon
abbrev shimonNeedsAaron (live : Bool) := live

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["ר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 14).take 2 = ["ר'", "שמעון"]) else
  if p = «aaron» then decide ((words.drop 20).take 1 = ["באהרן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 2).take 9 = ["החי", "טעון", "סמיכה", "ואין", "שעירי", "עבודת", "כוכבים", "טעונין", "סמיכה"]) ∧
    (hands false l ≠ hands true l ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 17).take 4 = ["חי", "טעון", "סמיכה", "באהרן"]) ∧
    (hands true false = true ∧ shimonNeedsAaron false = false ∧ shimonNeedsAaron true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatTheLiveGoatSpecifies
