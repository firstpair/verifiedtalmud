import VerifiedTalmud.Catalog
/-! 50b:3–4. Under Rabbi Tarfon the buyer may renege all day, modeled as 24 hours; under the Rabbis only for the time it takes to show a merchant or relative, modeled as one hour. The overcharge is counted in twelfths of the price, so a sixth is 2 and a third is 4. An overcharge of exactly a sixth is waived for Rabbi Tarfon but is exploitation for the Rabbis. -/
namespace Talmud.MerchantsOfLodAndTheSixth
open Catalog

def paragraph3 : List String := ["תפשוט", "דבטול", "מקח", "לרבנן", "לעולם", "חוזר", "דכיון", "דאמר", "להו", "רבי", "טרפון", "הויא", "אונאה", "שמחו", "כי", "אמר", "להו", "כל", "היום", "חזרו"]
def paragraph4 : List String := ["דאי", "סלקא", "דעתך", "דבטול", "מקח", "לרבנן", "בכדי", "שיראה", "לתגר", "או", "לקרובו", "במאי", "שמחו", "שמחו", "בשתות", "עצמה", "דלרבי", "טרפון", "מחילה", "ולרבנן", "אונאה"]

def words : List String := paragraph3 ++ paragraph4
abbrev renegeHours (tarfon : Bool) : Nat := if tarfon then 24 else 1
abbrev onaahFor (tarfon : Bool) (twelfths : Nat) : Bool := if tarfon then decide (2 < twelfths) && decide (twelfths ≤ 4) else decide (twelfths = 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 9).take 2 = ["רבי", "טרפון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 14).take 6 = ["כי", "אמר", "להו", "כל", "היום", "חזרו"]) ∧
    (renegeHours true = 24 ∧ renegeHours false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 33).take 8 = ["שמחו", "בשתות", "עצמה", "דלרבי", "טרפון", "מחילה", "ולרבנן", "אונאה"]) ∧
    (onaahFor true 2 = false ∧ onaahFor false 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MerchantsOfLodAndTheSixth
