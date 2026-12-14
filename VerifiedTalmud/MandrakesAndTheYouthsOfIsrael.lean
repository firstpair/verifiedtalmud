import VerifiedTalmud.Catalog
/-! 21b:2–3. The first flag marks the full-fledged righteous, the second the future time. Both baskets of figs will yield fragrance in the future. The first flag marks the young men of Israel, the second having tasted sin. -/
namespace Talmud.MandrakesAndTheYouthsOfIsrael
open Catalog

def paragraph2 : List String := ["תאנים", "הטובות", "אלו", "צדיקים", "גמורים", "תאנים", "הרעות", "אלו", "רשעים", "גמורים", "ושמא", "תאמר", "אבד", "סברם", "ובטל", "סיכוים", "ת\"ל", "הדודאים", "נתנו", "ריח", "אלו", "ואלו", "עתידין", "שיתנו", "ריח"]
def paragraph3 : List String := ["דרש", "רבא", "מאי", "דכתיב", "(שיר", "השירים", "ז,", "יד)", "הדודאים", "נתנו", "ריח", "אלו", "בחורי", "ישראל", "שלא", "טעמו", "טעם", "חטא"]

def words : List String := paragraph2 ++ paragraph3
abbrev fragrant (righteous future : Bool) : Bool := righteous || future
abbrev mandrake (young tastedSin : Bool) : Bool := young && !tastedSin

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 25).take 2 = ["דרש", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 20).take 5 = ["אלו", "ואלו", "עתידין", "שיתנו", "ריח"]) ∧
    (fragrant false true = true ∧ fragrant true false = true ∧ fragrant false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 36).take 7 = ["אלו", "בחורי", "ישראל", "שלא", "טעמו", "טעם", "חטא"]) ∧
    (mandrake true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MandrakesAndTheYouthsOfIsrael
