import VerifiedTalmud.Catalog
/-! 127a:18–19. Only animals whose mating and gestation are alike can breed with each other. The first flag is like mating; the second like gestation. Rav Huna bar Torta, who reports the sight, is left unnamed: he has no catalog entry. Rav calls it a miracle within a miracle, for punishment: the offspring was born though the kinds could not breed. The first flag is that the kinds could breed; the second that offspring was born. -/
namespace Talmud.CrossbreedingMiracleOfTheArod
open Catalog

def paragraph18 : List String := ["והאמר", "מר", "כל", "שתשמישן", "ועיבורן", "שוה", "יולדין", "ומגדלין", "זה", "מזה", "וכל", "שאין", "תשמישן", "ועיבורן", "שוה", "אין", "יולדין", "ומגדלין", "זה", "מזה"]
def paragraph19 : List String := ["אמר", "רב", "נס", "בתוך", "נס", "האי", "פורענותא", "הוא", "מאי", "נס", "בתוך", "נס", "לפורענות:"]

def words : List String := paragraph18 ++ paragraph19
abbrev canInterbreed (sameMating sameGestation : Bool) := sameMating && sameGestation
abbrev miraculousBirth (couldInterbreed offspringBorn : Bool) := !couldInterbreed && offspringBorn

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 20).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 8 = ["כל", "שתשמישן", "ועיבורן", "שוה", "יולדין", "ומגדלין", "זה", "מזה"]) ∧
    (canInterbreed true g = g ∧ canInterbreed false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 22).take 3 = ["נס", "בתוך", "נס"]) ∧
    (miraculousBirth false b = b ∧ miraculousBirth true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CrossbreedingMiracleOfTheArod
