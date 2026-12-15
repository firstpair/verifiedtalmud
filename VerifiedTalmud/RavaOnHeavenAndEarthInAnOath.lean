import VerifiedTalmud.Catalog
/-! 35b:2–3. He asks whether heaven and earth could designate their owner. The answer distinguishes a possible reading from one forced by the absence of another referent. Heaven and earth themselves can be meant. The reply treats the compassionate and gracious titles as lacking such an alternative here. -/
namespace Talmud.RavaOnHeavenAndEarthInAnOath
open Catalog

def paragraph2 : List String := ["א\"ל", "רבא", "אי", "הכי", "בשמים", "ובארץ", "נמי", "במי", "שהשמים", "והארץ", "שלו", "קאמר"]
def paragraph3 : List String := ["הכי", "השתא", "התם", "כיון", "דליכא", "מידי", "אחרינא", "דאיקרי", "רחום", "וחנון", "ודאי", "במי", "שהוא", "חנון", "ודאי", "במי", "שהוא", "רחום", "קאמר", "הכא", "כיון", "דאיכא", "שמים", "וארץ", "בשמים", "ובארץ", "קאמר"]

def words : List String := paragraph2 ++ paragraph3
abbrev forcedReference (independentReferent : Bool) := !independentReferent

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 4).take 8 = ["בשמים", "ובארץ", "נמי", "במי", "שהשמים", "והארץ", "שלו", "קאמר"]) ∧
    (forcedReference false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 32).take 7 = ["כיון", "דאיכא", "שמים", "וארץ", "בשמים", "ובארץ", "קאמר"]) ∧
    (forcedReference true = false ∧ forcedReference true ≠ forcedReference false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaOnHeavenAndEarthInAnOath
