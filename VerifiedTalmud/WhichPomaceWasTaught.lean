import VerifiedTalmud.Catalog
/-! 47b:10–11. The question is whether the Mishnah meant only olive pomace. The third flag is the broad reading. Rabbi Zeira reports the ruling in the name of one of the house of Rabbi Yannai. -/
namespace Talmud.WhichPomaceWasTaught
open Catalog

def paragraph10 : List String := ["גמ׳", "איבעיא", "להו", "גפת", "של", "זיתים", "תנן", "אבל", "דשומשמין", "שפיר", "דמי", "או", "דילמא", "דשומשמין", "תנן", "וכל", "שכן", "דזיתים"]
def paragraph11 : List String := ["ת\"ש", "דאמר", "ר'", "זירא", "משום", "חד", "דבי", "ר'", "ינאי", "קופה", "שטמן", "בה", "אסור", "להניחה", "על", "גפת", "של", "זיתים", "ש\"מ", "של", "זיתים", "תנן"]

def words : List String := paragraph10 ++ paragraph11
abbrev forbiddenForInsulating (olive sesame broadReading : Bool) := olive || (sesame && broadReading)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 21).take 3 = ["זירא", "משום", "חד"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 3).take 8 = ["גפת", "של", "זיתים", "תנן", "אבל", "דשומשמין", "שפיר", "דמי"]) ∧
    (forbiddenForInsulating false true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e s : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 27).take 9 = ["קופה", "שטמן", "בה", "אסור", "להניחה", "על", "גפת", "של", "זיתים"]) ∧
    (forbiddenForInsulating true e s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.WhichPomaceWasTaught
