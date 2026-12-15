import VerifiedTalmud.Catalog
/-! 51b:12–13. The objection invokes a written plan received from God. Preserve the opening words following the Chronicles reference. The sages found a verse and interpreted it. The verse itself is outside these words. -/
namespace Talmud.AChangeAndItsScripturalBasis
open Catalog

def paragraph12 : List String := ["היכי", "עביד", "הכי", "והכתיב", "(דברי", "הימים", "א", "כח,", "יט)", "הכל", "בכתב", "מיד", "ה'", "עלי", "השכיל"]
def paragraph13 : List String := ["אמר", "רב", "קרא", "אשכחו", "ודרוש"]

def words : List String := paragraph12 ++ paragraph13
abbrev basis := paragraph12.drop 9
abbrev reply := paragraph13.drop 2

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 16).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 3 = ["היכי", "עביד", "הכי"] ∧
     (words.drop 9).take 6 = ["הכל", "בכתב", "מיד", "ה'", "עלי", "השכיל"]) ∧
    (basis.take 4 = ["הכל","בכתב","מיד","ה'"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 15).take 5 = ["אמר", "רב", "קרא", "אשכחו", "ודרוש"]) ∧
    (reply = ["קרא","אשכחו","ודרוש"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AChangeAndItsScripturalBasis
