import VerifiedTalmud.Catalog
/-! 6a:6–7. The first flag marks the opposing tannaitic view. It applies only where there are no stakes along the wall. The tanna’s name is bracketed in the text and he is not linked. -/
namespace Talmud.SidesOfThePublicDomain
open Catalog

def paragraph6 : List String := ["מתקיף", "לה", "רב", "פפא", "הניחא", "לרבנן", "דאמרי", "צדי", "רה\"ר", "לאו", "כרה\"ר", "דמי", "אלא", "לר'", "אליעזר", "(בן", "יעקב)", "דאמר", "צדי", "רה\"ר", "כרה\"ר", "דמי", "מאי", "איכא", "למימר"]
def paragraph7 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרב", "איקא", "אימור", "דשמעת", "לר\"א", "(בן", "יעקב)", "דאמר", "צדי", "רה\"ר", "כרה\"ר", "דמי", "היכא", "דליכא", "חיפופי", "אבל", "היכא", "דאיכא", "חיפופי", "מי", "שמעת", "ליה", "הלכך", "להא", "דמיא"]

def words : List String := paragraph6 ++ paragraph7
abbrev likePublic (followsEliezer stakes : Bool) := followsEliezer && !stakes

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רב", "פפא"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 26).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 0).take 8 = ["מתקיף", "לה", "רב", "פפא", "הניחא", "לרבנן", "דאמרי", "צדי"]) ∧
    (likePublic false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 41).take 7 = ["היכא", "דליכא", "חיפופי", "אבל", "היכא", "דאיכא", "חיפופי"]) ∧
    (likePublic true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SidesOfThePublicDomain
