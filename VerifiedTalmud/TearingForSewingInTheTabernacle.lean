import VerifiedTalmud.Catalog
/-! 74b:10. Model only the act and its stated purpose. Other conditions of liability are outside this fragment. The two named respondents introduce a shared explanation that continues beyond this paragraph. -/
namespace Talmud.TearingForSewingInTheTabernacle
open Catalog

def words : List String := ["הקורע", "על", "מנת", "לתפור:", "קריעה", "במשכן", "מי", "הוה", "רבה", "ורבי", "זירא", "דאמרי", "תרווייהו"]

abbrev citedAct (tears plansSewing : Bool) := tears && plansSewing
abbrev respondents := [«rabbah-b-nachmani»,«rav-zera»]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 8).take 1 = ["רבה"]) else
  if p = «rav-zera» then decide ((words.drop 9).take 2 = ["ורבי", "זירא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 4 = ["הקורע", "על", "מנת", "לתפור:"]) ∧
    (citedAct t false = false ∧ citedAct t true = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 4).take 4 = ["קריעה", "במשכן", "מי", "הוה"] ∧
     (words.drop 8).take 5 = ["רבה", "ורבי", "זירא", "דאמרי", "תרווייהו"]) ∧
    (respondents.Nodup ∧ respondents.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TearingForSewingInTheTabernacle
