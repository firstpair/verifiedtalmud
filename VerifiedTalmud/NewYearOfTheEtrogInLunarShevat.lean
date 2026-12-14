import VerifiedTalmud.Catalog
/-! 15a:5. Months are numbered from Nisan, so Shevat is 11. Rabbi Yannai answers Shevat. The first flag marks the Shevat of the lunar months rather than of the solar season; he answers the lunar month. -/
namespace Talmud.NewYearOfTheEtrogInLunarShevat
open Catalog

def words : List String := ["בעא", "מיניה", "ר'", "יוחנן", "מרבי", "ינאי", "אתרוג", "ר\"ה", "שלו", "אימתי", "א\"ל", "שבט", "שבט", "דחדשים", "או", "שבט", "דתקופה", "א\"ל", "דחדשים"]

abbrev etrogNewYear (lunar : Bool) (month : Nat) : Bool := lunar && month == 11

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 3 = ["יוחנן", "מרבי", "ינאי"]) else
  if p = «rabbi-yannai» then decide ((words.drop 4).take 2 = ["מרבי", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 4).take 3 = ["מרבי", "ינאי", "אתרוג"]) ∧
    (etrogNewYear true 11 = true ∧ etrogNewYear true 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 12).take 5 = ["שבט", "דחדשים", "או", "שבט", "דתקופה"]) ∧
    (etrogNewYear false 11 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NewYearOfTheEtrogInLunarShevat
