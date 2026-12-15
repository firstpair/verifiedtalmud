import VerifiedTalmud.Catalog
/-! 12b:17–18. A single verse is not a portion Moses set apart; flags: Moses divided it, it is a whole portion. A portion that Moses our teacher divided we divide; one he did not, we do not. -/
namespace Talmud.OnlyPortionsMosesDivided
open Catalog

def paragraph17 : List String := ["ולימא", "האי", "פסוקא", "ותו", "לא"]
def paragraph18 : List String := ["גמירי", "כל", "פרשה", "דפסקה", "משה", "רבינו", "פסקינן", "דלא", "פסקה", "משה", "רבינו", "לא", "פסקינן"]

def words : List String := paragraph17 ++ paragraph18
abbrev readAlone (mosesDivided isPortion : Bool) : Bool := mosesDivided && isPortion

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 9).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 0).take 5 = ["ולימא", "האי", "פסוקא", "ותו", "לא"]) ∧
    (readAlone false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 6).take 6 = ["כל", "פרשה", "דפסקה", "משה", "רבינו", "פסקינן"]) ∧
    (readAlone a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.OnlyPortionsMosesDivided
