import VerifiedTalmud.Catalog
/-! 165b:19–20. “Silver” is at least one silver dinar; “silver dinars” at least two. Rabbi Elazar requires coin, not a bar; Rav Pappa speaks of a place where small silver coins do not circulate. The flags mark coinage and circulation. -/
namespace Talmud.SilverMeansCoinedDinars
open Catalog

def paragraph19 : List String := ["גמ׳", "תנו", "רבנן", "אמר", "כסף", "אין", "פחות", "מדינר", "כסף", "כסף", "דינרין", "ודינרין", "כסף", "אין", "פחות", "משני", "דינרין", "כסף", "כסף", "בדינרין", "אין", "פחות", "מבשני", "דינרין", "דהב", "כסף"]
def paragraph20 : List String := ["אמר", "מר", "כסף", "אין", "פחות", "מדינר", "כסף", "ואימא", "נסכא", "אמר", "רבי", "אלעזר", "דכתוב", "ביה", "מטבע", "ואימא", "פריטי", "אמר", "רב", "פפא", "באתרא", "דלא", "סגי", "פריטי", "דכספא"]

def words : List String := paragraph19 ++ paragraph20
abbrev minDinars (plural : Bool) : Nat := if plural then 2 else 1
abbrev valid (coined circulates : Bool) := coined && circulates

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 37).take 2 = ["אלעזר", "דכתוב"]) else
  if p = «rav-pappa» then decide ((words.drop 44).take 3 = ["רב", "פפא", "באתרא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 4).take 5 = ["כסף", "אין", "פחות", "מדינר", "כסף"]) ∧
    (minDinars false = 1 ∧ minDinars true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 46).take 4 = ["באתרא", "דלא", "סגי", "פריטי"]) ∧
    (valid true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SilverMeansCoinedDinars
