import VerifiedTalmud.Catalog
/-! 36b:9. Rabbi Eliezer requires a divorce here only because the yavam may have violated the Torah prohibition of a brother's wife. The first flag is a Torah prohibition; the second Rabbi Eliezer's view. There the prohibition is rabbinic, and Rabbi Eliezer agrees with the Rabbis. He is taken to be Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.BrothersWifeByTorahLaw
open Catalog

def words : List String := ["א\"ל", "אביי", "ממאי", "דלמא", "לא", "היא", "עד", "כאן", "לא", "קאמר", "ר'", "אליעזר", "הכא", "אלא", "משום", "דקפגע", "באיסור", "אשת", "אח", "דאורייתא", "אבל", "התם", "דרבנן", "כרבנן", "סבירא", "ליה"]

abbrev mustDivorce (torahProhibition eliezer : Bool) : Bool := torahProhibition && eliezer

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 1 = ["אליעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 6 = ["משום", "דקפגע", "באיסור", "אשת", "אח", "דאורייתא"]) ∧
    (mustDivorce true true = true ∧ mustDivorce false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 6 = ["אבל", "התם", "דרבנן", "כרבנן", "סבירא", "ליה"]) ∧
    (mustDivorce t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BrothersWifeByTorahLaw
