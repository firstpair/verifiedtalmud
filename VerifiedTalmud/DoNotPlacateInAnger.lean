import VerifiedTalmud.Catalog
/-! 7b:4. The first flag says he is in his anger, the second that one waited for it to pass. Rabbi Yoḥanan, in Rabbi Shimon ben Yoḥai’s name, says not to placate in the moment of anger. Plain רבי יוחנן is rabbi-yochanan-b-napacha. God said “My face will go, and I will give you rest”: wait until the anger passes, then give rest. -/
namespace Talmud.DoNotPlacateInAnger
open Catalog

def words : List String := ["וא\"ר", "יוחנן", "משום", "ר\"ש", "בן", "יוחי", "מנין", "שאין", "מרצין", "לו", "לאדם", "בשעת", "כעסו", "שנאמר", "(שמות", "לג,", "יד)", "פני", "ילכו", "והנחותי", "לך:"]

abbrev placate (angry waited : Bool) : Bool := !angry || waited

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 2 = ["בן", "יוחי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 7 = ["מנין", "שאין", "מרצין", "לו", "לאדם", "בשעת", "כעסו"]) ∧
    (placate true w = w ∧ placate false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 3 = ["פני", "ילכו", "והנחותי"]) ∧
    (placate true true = true ∧ placate true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoNotPlacateInAnger
