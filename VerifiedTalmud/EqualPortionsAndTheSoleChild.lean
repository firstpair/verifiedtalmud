import VerifiedTalmud.Catalog
/-! 110b:1–2. Model the suggested equal division between one son and one daughter in whole units for an even estate. This is the proposal under review. On the proposed equal-share model a sole child takes both halves. The separate citation already establishes the daughter’s capacity to inherit. -/
namespace Talmud.EqualPortionsAndTheSoleChild
open Catalog

def paragraph1 : List String := ["מאן", "כו'", "לירות", "אטו", "בר", "קשא", "דמתא", "לירות", "הכי", "קא", "אמינא", "איכא", "בן", "ובת", "לא", "האי", "לירות", "כוליה", "ולא", "האי", "לירות", "כוליה", "אלא", "כי", "הדדי", "לירתו"]
def paragraph2 : List String := ["א\"ל", "אביי", "ואצטריך", "קרא", "לאשמועינן", "היכא", "דלית", "ליה", "אלא", "חד", "ברא", "לירתינהו", "לכולהו", "נכסי", "ודלמא", "הא", "קמ\"ל", "דבת", "נמי", "בת", "ירושה", "היא", "ההוא", "(במדבר", "לו,", "ח)", "מוכל", "בת", "יורשת", "נחלה", "נפקא"]

def words : List String := paragraph1 ++ paragraph2
abbrev portion (joint : Bool) (estate : Nat) := if joint then estate / 2 else estate

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 27).take 1 = ["אביי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 3 = ["איכא", "בן", "ובת"] ∧
     (words.drop 22).take 4 = ["אלא", "כי", "הדדי", "לירתו"]) ∧
    (portion true (2*n) + portion true (2*n) = 2*n) := by
  refine ⟨by decide, ?_⟩
  unfold portion; simp; omega

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 26).take 5 = ["א\"ל", "אביי", "ואצטריך", "קרא", "לאשמועינן"] ∧
     (words.drop 35).take 5 = ["חד", "ברא", "לירתינהו", "לכולהו", "נכסי"] ∧
     (words.drop 52).take 5 = ["מוכל", "בת", "יורשת", "נחלה", "נפקא"]) ∧
    (portion false (2*n) - portion true (2*n) = n) := by
  refine ⟨by decide, ?_⟩
  unfold portion; simp; omega

end Talmud.EqualPortionsAndTheSoleChild
