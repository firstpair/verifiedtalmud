import VerifiedTalmud.Catalog
/-! 19a:6–7. The first flag marks blood from a woman, the second a kind the verse calls pure; the answer from the next paragraph is that such blood exists. The verse “between blood and blood” is read as between pure and impure blood; impure blood is from a woman and of an impure kind. -/
namespace Talmud.PureBloodInAWoman
open Catalog

def paragraph6 : List String := ["גמ׳", "מנלן", "דאיכא", "דם", "טהור", "באשה", "דלמא", "כל", "דם", "דאתי", "מינה", "טמא"]
def paragraph7 : List String := ["אמר", "רבי", "חמא", "בר", "יוסף", "אמר", "רבי", "אושעיא", "אמר", "קרא", "(דברים", "יז,", "ח)", "כי", "יפלא", "ממך", "דבר", "למשפט", "בין", "דם", "לדם", "בין", "דם", "טהור", "לדם", "טמא"]

def words : List String := paragraph6 ++ paragraph7
abbrev impure (fromWoman pureKind : Bool) := fromWoman && !pureKind

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hama-b-joseph» then decide ((words.drop 14).take 3 = ["חמא", "בר", "יוסף"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 18).take 3 = ["רבי", "אושעיא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-hama-b-joseph» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 1).take 5 = ["מנלן", "דאיכא", "דם", "טהור", "באשה"]) ∧
    (impure true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rebbi-hama-b-joseph» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 33).take 5 = ["בין", "דם", "טהור", "לדם", "טמא"]) ∧
    (impure true false = true ∧ impure false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PureBloodInAWoman
