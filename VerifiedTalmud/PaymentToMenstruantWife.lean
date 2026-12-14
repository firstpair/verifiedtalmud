import VerifiedTalmud.Catalog
/-! 29b:11–13. All forbidden relations are included except her, since she is not a prostitute. The verse says abomination, and that applies to her. Levi is taken as Levi ben Sisi. -/
namespace Talmud.PaymentToMenstruantWife
open Catalog

def paragraph11 : List String := ["אמר", "רב", "אחד", "אתנן", "זכר", "ואחד", "אתנן", "כל", "עריות", "אסור", "חוץ", "מאתנן", "אשתו", "נדה"]
def paragraph12 : List String := ["מ\"ט", "(דברים", "כג,", "יט)", "זונה", "כתיב", "והא", "לאו", "זונה", "היא"]
def paragraph13 : List String := ["ולוי", "אמר", "אפילו", "אשתו", "נדה", "מאי", "טעמא", "(דברים", "כג,", "יט)", "תועבה", "כתיב", "והא", "תועבה", "היא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev forbiddenForRav (forbiddenRelation ownWifeNidda : Bool) := forbiddenRelation && !ownWifeNidda
abbrev forbiddenForLevi (prostitute abomination : Bool) := prostitute || abomination

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אחד"]) else
  if p = «levi-b-sisi» then decide ((words.drop 24).take 2 = ["ולוי", "אמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 10).take 4 = ["חוץ", "מאתנן", "אשתו", "נדה"]) ∧
    (forbiddenForRav r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 34).take 5 = ["תועבה", "כתיב", "והא", "תועבה", "היא"]) ∧
    (forbiddenForLevi p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PaymentToMenstruantWife
