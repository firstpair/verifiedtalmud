import VerifiedTalmud.Catalog
/-! 17a:14–15. The second flag marks a time of entering the Temple. Outside that time he is permitted. Rabbi would forbid wine always, but the long ruin of the Temple relaxes it. Abaye says that priests who drink today follow Rabbi. -/
namespace Talmud.PriestsAndWineToday
open Catalog

def paragraph14 : List String := ["אי", "הכי", "אפילו", "האידנא", "נמי", "דומיא", "דשתויי", "יין", "מה", "שתויי", "יין", "בזמן", "ביאה", "הוא", "דאסור", "שלא", "בזמן", "ביאה", "שרי", "אף", "הכא", "נמי"]
def paragraph15 : List String := ["והתניא", "רבי", "אומר", "אומר", "אני", "כהנים", "אסורין", "לשתות", "יין", "לעולם", "אבל", "מה", "אעשה", "שתקנתו", "קלקלתו", "ואמר", "אביי", "כמאן", "שתו", "האידנא", "כהני", "חמרא"]

def words : List String := paragraph14 ++ paragraph15
abbrev barred (drank serviceTime : Bool) := drank && serviceTime
abbrev drinksToday (decreeStands ruinPermits : Bool) := !decreeStands || ruinPermits

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 23).take 4 = ["רבי", "אומר", "אומר", "אני"]) else
  if p = «abaye» then decide ((words.drop 37).take 2 = ["ואמר", "אביי"]) else
  false

theorem textualCase (d s : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 11 = ["מה", "שתויי", "יין", "בזמן", "ביאה", "הוא", "דאסור", "שלא", "בזמן", "ביאה", "שרי"]) ∧
    (barred d s = true ↔ d = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem consequence (d r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 27).take 10 = ["כהנים", "אסורין", "לשתות", "יין", "לעולם", "אבל", "מה", "אעשה", "שתקנתו", "קלקלתו"]) ∧
    (drinksToday d r = false ↔ d = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.PriestsAndWineToday
