import VerifiedTalmud.Catalog
/-! 29a:1. Continue Rabbi Abba bar Kahana’s list about Gideon from 28b. With the bracketed vessel clause included, the five here join three from the preceding page. Removing the vessel entry while keeping the wood entry leaves the enumeration one short. -/
namespace Talmud.GideonsEightExceptionsAcrossThePage
open Catalog

def words : List String := ["וכלי", "שרת", "[וכלי", "אשירה]", "ועצי", "אשירה", "ומוקצה", "ונעבד"]

abbrev earlier308 := ["place","night","officiant"]
abbrev here308 := ["service vessels","tree vessels","tree wood","designated","worshipped"]

theorem textualCase  :
    ((words.drop 0).take 6 = ["וכלי", "שרת", "[וכלי", "אשירה]", "ועצי", "אשירה"] ∧
     (words.drop 6).take 2 = ["ומוקצה", "ונעבד"]) ∧
    ((earlier308 ++ here308).length = 8 ∧ (earlier308 ++ here308).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["[וכלי", "אשירה]", "ועצי", "אשירה"]) ∧
    ((earlier308 ++ here308.erase "tree vessels").length = 7 ∧ "tree wood" ∈ here308.erase "tree vessels") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GideonsEightExceptionsAcrossThePage
