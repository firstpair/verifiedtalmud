import VerifiedTalmud.Catalog
/-! 16a:8. The flag marks Rabbi Eliezer’s view, the number counts the days already observed. The first view: impurity on the thirtieth day cancels all thirty. Rabbi Eliezer says it cancels only seven. Plain Rabbi Eliezer of the mishna is taken to be Rabbi Eliezer ben Hyrcanus. The English is shifted one paragraph here by the closing line of the chapter. -/
namespace Talmud.ImpurityOnTheThirtiethDay
open Catalog

def words : List String := ["גמ׳", "מי", "שאמר", "הריני", "נזיר", "ונטמא", "יום", "שלשים", "סותר", "את", "הכל", "רבי", "אליעזר", "אומר", "אינו", "סותר", "אלא", "שבעה"]

abbrev daysLost (eliezer : Bool) (served : Nat) : Nat := if eliezer then min 7 served else served

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 6 = ["ונטמא", "יום", "שלשים", "סותר", "את", "הכל"]) ∧
    (daysLost false 30 = 30) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 4 = ["אינו", "סותר", "אלא", "שבעה"]) ∧
    (daysLost true 30 = 7 ∧ daysLost true 30 + 23 = daysLost false 30) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpurityOnTheThirtiethDay
