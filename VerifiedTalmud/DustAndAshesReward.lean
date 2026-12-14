import VerifiedTalmud.Catalog
/-! 17a:17–18. A true flag means she merited and is cleared. Count the ashes of the heifer and the dust of the sota as one each. -/
namespace Talmud.DustAndAshesReward
open Catalog

def paragraph17 : List String := ["אמר", "רבא", "מפני", "מה", "אמרה", "תורה", "הבא", "עפר", "לסוטה", "זכתה", "יוצא", "ממנה", "בן", "כאברהם", "אבינו", "דכתיב", "ביה", "(בראשית", "יח,", "כז)", "עפר", "ואפר", "לא", "זכתה", "תחזור", "לעפרה"]
def paragraph18 : List String := ["דריש", "רבא", "בשכר", "שאמר", "אברהם", "אבינו", "ואנכי", "עפר", "ואפר", "זכו", "בניו", "לב'", "מצות", "אפר", "פרה", "ועפר", "סוטה"]

def words : List String := paragraph17 ++ paragraph18
abbrev returnsToDust (merited : Bool) := !merited

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "מפני"]) else
  if p = «abraham» then decide ((words.drop 13).take 2 = ["כאברהם", "אבינו"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 22).take 4 = ["לא", "זכתה", "תחזור", "לעפרה"]) ∧
    (returnsToDust m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (ash dust : Nat) :
    (inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 39).take 4 = ["אפר", "פרה", "ועפר", "סוטה"]) ∧
    (ash = 1 → dust = 1 → ash + dust = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DustAndAshesReward
