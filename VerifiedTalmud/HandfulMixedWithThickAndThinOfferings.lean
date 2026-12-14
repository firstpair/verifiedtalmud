import VerifiedTalmud.Catalog
/-! 22a:6–7. Kinds: 0 another handful, 1 a priest’s meal-offering, 2 the anointed priest’s, 3 the meal-offering of libations. The first tanna holds the mixture fit in every case. The anointed priest’s and the libation offerings are mixed thin, so they absorb from the thick handful; the others remain fit. -/
namespace Talmud.HandfulMixedWithThickAndThinOfferings
open Catalog

def paragraph6 : List String := ["מתני׳", "נתערב", "קומצה", "בקומץ", "חבירתה", "במנחת", "כהנים", "במנחת", "כהן", "משיח", "במנחת", "נסכים", "כשרה"]
def paragraph7 : List String := ["רבי", "יהודה", "אומר", "במנחת", "כהן", "משיח", "במנחת", "נסכים", "פסולה", "שזו", "בלילתה", "עבה", "וזו", "בלילתה", "רכה", "והן", "בולעות", "זו", "מזו:"]

def words : List String := paragraph6 ++ paragraph7
abbrev validMix (yehuda : Bool) (kind : Nat) : Bool := !yehuda || decide (kind ≤ 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 6 = ["במנחת", "כהן", "משיח", "במנחת", "נסכים", "כשרה"]) ∧
    (validMix false 2 = true ∧ validMix false 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 9 = ["שזו", "בלילתה", "עבה", "וזו", "בלילתה", "רכה", "והן", "בולעות", "זו"]) ∧
    (validMix true 2 = false ∧ validMix true 3 = false ∧ validMix true 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandfulMixedWithThickAndThinOfferings
