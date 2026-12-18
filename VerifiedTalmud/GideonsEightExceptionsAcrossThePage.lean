import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 29a:1. Continue Rabbi Abba bar Kahana’s list about Gideon from 28b. With the bracketed vessel clause included, the five here join three from the preceding page. Removing the vessel entry while keeping the wood entry leaves the enumeration one short. -/
namespace Talmud.GideonsEightExceptionsAcrossThePage
open Catalog

def words : List String := ["וכלי", "שרת", "[וכלי", "אשירה]", "ועצי", "אשירה", "ומוקצה", "ונעבד"]

abbrev earlier308 := ["place","night","officiant"]
abbrev here308 := ["service vessels","tree vessels","tree wood","designated","worshipped"]


def contextAt28b : List String := ["רבי", "אבא", "בר", "כהנא", "שמנה", "דברים", "התירו", "באותו", "לילה", "חוץ", "ולילה", "וזרות"]

def participant (p : Person) : Bool :=
  if p = «gideon» then decide ((words.drop 4).take 2 = ["ועצי", "אשירה"]) else
  if p = «rebbi-abba-b-kahana» then decide (contextAt28b.take 4 = ["רבי","אבא","בר","כהנא"] ∧ (words.drop 6).take 2 = ["ומוקצה", "ונעבד"]) else
  false

theorem textualCase  :
    (participant «gideon» = true ∧
     participant «rebbi-abba-b-kahana» = true) ∧
    (((words.drop 0).take 6 = ["וכלי", "שרת", "[וכלי", "אשירה]", "ועצי", "אשירה"] ∧
     (words.drop 6).take 2 = ["ומוקצה", "ונעבד"]) ∧
    ((earlier308 ++ here308).length = 8 ∧ (earlier308 ++ here308).Nodup)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «gideon» = true ∧
     participant «rebbi-abba-b-kahana» = true) ∧
    (((words.drop 2).take 4 = ["[וכלי", "אשירה]", "ועצי", "אשירה"]) ∧
    ((earlier308 ++ here308.erase "tree vessels").length = 7 ∧ "tree wood" ∈ here308.erase "tree vessels")) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GideonsEightExceptionsAcrossThePage
