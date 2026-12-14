import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10b:9. The flags mark the two readings of the word. The question treats them as alternatives. Record the direction of the question. The paragraph leaves it unresolved. -/
namespace Talmud.KinaAmbiguity
open Catalog

def words : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרב", "חייא", "לרב", "אשי", "קינה", "מאי", "קינה", "של", "תרנגולין", "קאמר", "או", "דילמא", "לשון", "דקונם", "תיבעי"]

abbrev vow (coop konam : Bool) := konam && !coop
abbrev asked (p : Person) : Option Person := if p = «rav-aha-b-rav-hiyya» then some «rav-ashi» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-hiyya» then decide ((words.drop 3).take 4 = ["אחא", "בריה", "דרב", "חייא"]) else
  if p = «rav-ashi» then decide ((words.drop 8).take 1 = ["אשי"]) else
  false

theorem textualCase (c k : Bool) :
    (inPassage «rav-aha-b-rav-hiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 8 = ["קינה", "של", "תרנגולין", "קאמר", "או", "דילמא", "לשון", "דקונם"]) ∧
    (vow c k = true ↔ c = false ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases k <;> decide

theorem consequence  :
    (inPassage «rav-aha-b-rav-hiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 9 = ["אמר", "ליה", "רב", "אחא", "בריה", "דרב", "חייא", "לרב", "אשי"] ∧
     (words.drop 19).take 1 = ["תיבעי"]) ∧
    (asked «rav-aha-b-rav-hiyya» = some «rav-ashi» ∧ asked «rav-ashi» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KinaAmbiguity
