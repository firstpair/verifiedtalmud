import VerifiedTalmud.Catalog
/-! 74b:11–13. From the hunger in the desert: both are communal and both by Heaven. The first flag marks a communal affliction, the second one by Heaven. Laban spoke of individuals, and Egypt afflicted by human hands. Rav Idi bar Avin in paragraph 1 is outside the span. -/
namespace Talmud.AfflictionLearnedFromHunger
open Catalog

def paragraph11 : List String := ["דבי", "רבי", "ישמעאל", "תנא", "נאמר", "כאן", "ענוי", "ונאמר", "להלן", "ענוי", "מה", "להלן", "ענוי", "רעבון", "אף", "כאן", "ענוי", "רעבון"]
def paragraph12 : List String := ["ונילף", "(בראשית", "לא,", "נ)", "מאם", "תענה", "את", "בנותי", "דנין", "ענוי", "דרבים", "מענוי", "דרבים", "ואין", "דנין", "ענוי", "דרבים", "מענוי", "דיחיד"]
def paragraph13 : List String := ["ונילף", "מענוי", "דמצרים", "דכתיב", "(דברים", "כו,", "ז)", "וירא", "את", "ענינו", "ואמרינן", "זו", "פרישות", "דרך", "ארץ", "אלא", "דנין", "ענוי", "בידי", "שמים", "מענוי", "בידי", "שמים", "ואין", "דנין", "ענוי", "בידי", "שמים", "מענוי", "בידי", "אדם"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev derivable (bothCommunal bothByHeaven : Bool) := bothCommunal && bothByHeaven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 4 = ["אף", "כאן", "ענוי", "רעבון"]) ∧
    (derivable true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 60).take 8 = ["ואין", "דנין", "ענוי", "בידי", "שמים", "מענוי", "בידי", "אדם"]) ∧
    (derivable c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AfflictionLearnedFromHunger
