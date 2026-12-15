import VerifiedTalmud.Catalog
/-! 31b:6. The flag marks the east wind at the end of Sukkot, one of the three times. Rabbi Yehuda is the Tanna Rabbi Yehuda bar Ilai. Three times a year, the first when the east wind blows at the season after Sukkot. -/
namespace Talmud.EastWindAfterSukkot
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "בג'", "פרקים", "כו':", "תנא", "בקידום", "של", "מוצאי", "החג", "של", "תקופה"]

abbrev checkTimes (perYear : Nat) (eastWindAfterSukkot : Bool) : Bool := decide (perYear = 3) && eastWindAfterSukkot

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["בקידום", "של", "מוצאי", "החג"]) ∧
    (checkTimes 3 e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 2 = ["של", "תקופה"]) ∧
    (n = 3 → checkTimes n true = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

end Talmud.EastWindAfterSukkot
