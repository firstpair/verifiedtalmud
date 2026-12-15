import VerifiedTalmud.Catalog
/-! 47b:16–17. Only to the residents of Mavrakhta, for whom the whole town is like four cubits, since the halakha follows Rabbi Yoḥanan; the flags mark a local buyer and Rabbi Yoḥanan’s ruling. Rabbi Ḥiyya; anyone the model marks as teaching it is he. -/
namespace Talmud.RavaReconsidersTheRamsOfMavrakhta
open Catalog

def paragraph16 : List String := ["הדר", "אמר", "רבא", "ליזדבנו", "לבני", "מברכתא", "דכולה", "מברכתא", "לדידהו", "כד'", "אמות", "דמיא"]
def paragraph17 : List String := ["תני", "רבי", "חייא", "חרם", "שבין", "תחומי", "שבת", "צריך"]

def words : List String := paragraph16 ++ paragraph17
abbrev maySell (localBuyer : Bool) (yochananRuling : Bool) : Bool := localBuyer || !yochananRuling
abbrev taught (p : Person) : Bool := decide (p = «rabbi-chiyya»)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 13).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 3).take 3 = ["ליזדבנו", "לבני", "מברכתא"]) ∧
    (maySell true y = true ∧ maySell false true = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 12).take 3 = ["תני", "רבי", "חייא"]) ∧
    (∀ p : Person, taught p = true → p = «rabbi-chiyya») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavaReconsidersTheRamsOfMavrakhta
