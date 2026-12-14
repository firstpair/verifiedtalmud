import VerifiedTalmud.Catalog
/-! 109b:1–2. The first flag marks an untorn udder, the second that it was cooked; Rav says one does not transgress and it is permitted. רבי זירא is the catalog entry rav-zera (Rabbi Zeira). The first flag marks that the tanna phrases the first clause after the heart clause, the second a transgression; the wording is borrowed from the heart clause, so it does not imply a prohibition for the udder. -/
namespace Talmud.UdderCookedUntorn
open Catalog

def paragraph1 : List String := ["אמר", "רבי", "זירא", "אמר", "רב", "אינו", "עובר", "עליו", "ומותר", "והא", "אנן", "תנן", "אינו", "עובר", "עליו", "מיעבר", "הוא", "דלא", "עבר", "הא", "איסורא", "איכא"]
def paragraph2 : List String := ["בדין", "הוא", "דאיסורא", "נמי", "ליכא", "ואיידי", "דבעא", "למיתנא", "סיפא", "הלב", "קורעו", "ומוציא", "את", "דמו", "לא", "קרעו", "אינו", "עובר", "עליו", "התם", "מיעבר", "הוא", "דלא", "עבר", "הא", "איסורא", "איכא", "תנא", "נמי", "רישא", "אינו", "עובר", "עליו"]

def words : List String := paragraph1 ++ paragraph2
abbrev permittedByRav (udderUntorn cooked : Bool) := udderUntorn && cooked
abbrev mishnaPhrasing (heartClause : Bool) (violates : Bool) : Bool := heartClause && !violates

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 5 = ["אמר", "רבי", "זירא", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 2).take 3 = ["זירא", "אמר", "רב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 4 = ["אינו", "עובר", "עליו", "ומותר"]) ∧
    (permittedByRav true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     (words.drop 27).take 9 = ["ואיידי", "דבעא", "למיתנא", "סיפא", "הלב", "קורעו", "ומוציא", "את", "דמו"]) ∧
    (mishnaPhrasing true v = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.UdderCookedUntorn
