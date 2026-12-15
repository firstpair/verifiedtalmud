import VerifiedTalmud.Catalog
/-! 44b:6. The objection requires space for Ze’eiri’s teaching. The list records only the extra demands raised here. The meal offerings and libations can be brought at night and even the next day. These are distinct requirements in the objection. -/
namespace Talmud.TwoDemandsOnTheOfferingVerses
open Catalog

def words : List String := ["ורבי", "נמי", "מיבעי", "ליה", "לכדזעירי", "ורבנן", "נמי", "מיבעי", "להו", "למנחתם", "ונסכיהם", "בלילה", "ומנחתם", "ונסכיהם", "אפי'", "למחר"]

inductive Need where | zeiri | night | tomorrow deriving DecidableEq
abbrev needs (rabbi : Bool) : List Need := if rabbi then [.zeiri] else [.night,.tomorrow]

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["ורבי"]) else
  if p = «zeiri» then decide ((words.drop 4).take 1 = ["לכדזעירי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 0).take 5 = ["ורבי", "נמי", "מיבעי", "ליה", "לכדזעירי"]) ∧
    (Need.zeiri ∈ needs true ∧ Need.zeiri ∉ needs false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 9).take 3 = ["למנחתם", "ונסכיהם", "בלילה"] ∧
     (words.drop 12).take 4 = ["ומנחתם", "ונסכיהם", "אפי'", "למחר"]) ∧
    (Need.night ∈ needs false ∧ Need.tomorrow ∈ needs false ∧ (needs false).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoDemandsOnTheOfferingVerses
