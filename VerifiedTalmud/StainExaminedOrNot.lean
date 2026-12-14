import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 53a:1. The first argument marks whether she examined. When she examined, Rabbi prefers the Sages, who are not a catalog person. The concern is for an earlier sighting behind the stain. An examination removes it. -/
namespace Talmud.StainExaminedOrNot
open Catalog

def words : List String := ["אמר", "רבי", "נראין", "דברי", "רבי", "יהודה", "בן", "אגרא", "בשלא", "בדקה", "ודברי", "חכמים", "בשבדקה"]

abbrev concern (stainSeen examined : Bool) := stainSeen && !examined
abbrev favoured (examined : Bool) (p : Person) : Bool := if examined then false else if p = «rabbi-yehudah-b-agra» then true else false

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "נראין"]) else
  if p = «rabbi-yehudah-b-agra» then decide ((words.drop 5).take 3 = ["יהודה", "בן", "אגרא"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-agra» = true ∧
     (words.drop 2).take 8 = ["נראין", "דברי", "רבי", "יהודה", "בן", "אגרא", "בשלא", "בדקה"]) ∧
    (favoured false «rabbi-yehudah-b-agra» = true ∧ favoured true «rabbi-yehudah-b-agra» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-agra» = true ∧
     (words.drop 10).take 3 = ["ודברי", "חכמים", "בשבדקה"]) ∧
    (concern true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.StainExaminedOrNot
