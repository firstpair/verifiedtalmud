import VerifiedTalmud.Catalog
/-! 18a:14–15. The flag records that the fish has a spine. The passage rejects this reason from observation. The flag records that other rivers now flow into it. Ravina, who adds the qualification, has a namesake and is not modeled. -/
namespace Talmud.SmallFishOfBavNahara
open Catalog

def paragraph14 : List String := ["כי", "הא", "דאמר", "אביי", "האי", "צחנתא", "דבב", "נהרא", "שריא", "מאי", "טעמא", "אילימא", "משום", "דרדיפי", "מיא", "והאי", "דג", "טמא", "כיון", "דלית", "ליה", "חוט", "השדרה", "לא", "מצי", "קאים", "והא", "קא", "חזינן", "דקאי"]
def paragraph15 : List String := ["אלא", "משום", "דמליחי", "מיא", "והאי", "דג", "טמא", "כיון", "דלית", "ליה", "קילפי", "לא", "מצי", "קאי", "והא", "קא", "חזינן", "דקאי", "אלא", "משום", "דלא", "מרבה", "טינייהו", "דג", "טמא", "אמר", "רבינא", "והאידנא", "דשפכי", "נהר", "איתן", "ונהר", "גמדא", "להתם", "אסירא"]

def words : List String := paragraph14 ++ paragraph15
abbrev holdsInCurrent (spine : Bool) := spine
abbrev permitted (inflow : Bool) := !inflow

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 3).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 18).take 8 = ["כיון", "דלית", "ליה", "חוט", "השדרה", "לא", "מצי", "קאים"]) ∧
    (holdsInCurrent s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 57).take 8 = ["והאידנא", "דשפכי", "נהר", "איתן", "ונהר", "גמדא", "להתם", "אסירא"]) ∧
    (permitted i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SmallFishOfBavNahara
