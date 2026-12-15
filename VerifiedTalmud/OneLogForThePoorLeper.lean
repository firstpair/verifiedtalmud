import VerifiedTalmud.Catalog
/-! 89a:11–12. The flag is the view that a meal offering needs one log whatever its size; the number counts tenths of an ephah. Rabbi Neḥemya holds that view and reads the verse as fixing the poor leper’s offering at one tenth. Rabbi Eliezer ben Ya’akov, who agrees with him, is left unnamed because the catalog cannot tell its two entries apart. The rich leper brings three offerings and three tenths, so one offering goes with one tenth; the poor leper, with one offering, brings one tenth. -/
namespace Talmud.OneLogForThePoorLeper
open Catalog

def paragraph11 : List String := ["ורבי", "נחמיה", "ור'", "אליעזר", "(בן", "יעקב)", "האי", "עשרון", "בלול", "ולוג", "מאי", "עבדי", "ליה", "ההוא", "לגופיה", "דקא", "אמר", "רחמנא", "לייתי", "חד", "עשרון"]
def paragraph12 : List String := ["ואידך", "לגופיה", "לא", "צריך", "מדגלי", "רחמנא", "גבי", "מצורע", "ג'", "קרבנות", "וג'", "עשרונות", "הכא", "דחד", "קרבן", "חד", "עשרון"]

def words : List String := paragraph11 ++ paragraph12
abbrev oilLogs (perOffering : Bool) (tenths : Nat) : Nat := if perOffering then 1 else tenths
abbrev holdsPerOffering (p : Person) : Bool := decide (p = «rabbi-nehemiyah»)
abbrev tenthsPerOffering (tenths offerings : Nat) : Nat := tenths / offerings

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 0).take 2 = ["ורבי", "נחמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 18).take 3 = ["לייתי", "חד", "עשרון"]) ∧
    (oilLogs (holdsPerOffering «rabbi-nehemiyah») 3 = 1 ∧ oilLogs false 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 33).take 5 = ["הכא", "דחד", "קרבן", "חד", "עשרון"]) ∧
    (tenthsPerOffering 3 3 = 1 ∧ tenthsPerOffering 3 3 * 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneLogForThePoorLeper
