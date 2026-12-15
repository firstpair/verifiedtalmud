import VerifiedTalmud.Catalog
/-! 58b:14–15. The numbers are the four cubits and one cubit each for the base and the surrounding ledge. If the four cubits are counted beyond the base and the ledge they reach six cubits from the altar’s edge; included, only four. The flags mark that the view was heard explicitly from the Tanna and that it fits the mishna. The middle position was heard explicitly from Rabbi Yehuda, so the attribution goes to him; a view not so heard is not attributed. -/
namespace Talmud.FourCubitsBeyondBaseAndLedge
open Catalog

def paragraph14 : List String := ["מי", "סברת", "הני", "ארבע", "אמות", "בהדי", "אמה", "יסוד", "ואמה", "סובב", "ארבע", "אמות", "בר", "מאמה", "יסוד", "ואמה", "סובב"]
def paragraph15 : List String := ["ונוקמה", "כרבי", "יוסי", "ובממוצע", "משום", "דרבי", "יהודה", "שמענא", "ליה", "ממוצע", "בהדיא"]

def words : List String := paragraph14 ++ paragraph15
abbrev reach (cubits baseCubit ledgeCubit : Nat) : Nat := cubits + baseCubit + ledgeCubit
abbrev attributed (heardExplicitly fitsMishna : Bool) : Bool := heardExplicitly && fitsMishna

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 2 = ["כרבי", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 3 = ["דרבי", "יהודה", "שמענא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 7 = ["ארבע", "אמות", "בר", "מאמה", "יסוד", "ואמה", "סובב"]) ∧
    (reach 4 1 1 = 6 ∧ reach 4 0 0 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 6 = ["דרבי", "יהודה", "שמענא", "ליה", "ממוצע", "בהדיא"]) ∧
    (attributed true true = true ∧ attributed false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FourCubitsBeyondBaseAndLedge
