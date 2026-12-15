import VerifiedTalmud.Catalog
/-! 165b:21–22. “Gold” alone means no less than one gold dinar; “gold dinars” in the plural no less than two. Rabbi Elazar (ben Pedat): the document wrote “coin”. The first flag marks a written coin, the second a plural; without “coin” the baraita’s minimum does not apply. -/
namespace Talmud.GoldDinarsAndTheWrittenCoin
open Catalog

def paragraph21 : List String := ["תנו", "רבנן", "דהב", "אין", "פחות", "מדינר", "דהב", "דהב", "דינרין", "ודינרין", "דהב", "אין", "פחות", "משני", "דינרין", "דהב", "דהב", "בדינרין", "אין", "פחות", "מבשני", "דינרין", "כסף", "דהב"]
def paragraph22 : List String := ["אמר", "מר", "דהב", "אין", "פחות", "מדינר", "דהב", "אימא", "נסכא", "אמר", "רבי", "אלעזר", "דכתב", "מטבע"]

def words : List String := paragraph21 ++ paragraph22
abbrev minimum (plural : Bool) : Nat := if plural then 2 else 1
abbrev claim (writtenCoin plural : Bool) : Nat := if writtenCoin then minimum plural else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 34).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 7).take 9 = ["דהב", "דינרין", "ודינרין", "דהב", "אין", "פחות", "משני", "דינרין", "דהב"]) ∧
    (minimum false = 1 ∧ minimum true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 36).take 2 = ["דכתב", "מטבע"]) ∧
    (claim true false = 1 ∧ claim true true = 2 ∧ claim false true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoldDinarsAndTheWrittenCoin
