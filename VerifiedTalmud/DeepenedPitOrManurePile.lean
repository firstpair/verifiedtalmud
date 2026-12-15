import VerifiedTalmud.Catalog
/-! 4b:13. The first flag marks a pit already deepened in the sixth year, the second a pile of manure beside it. For one of Rabbi Zeira and Rabbi Abba bar Memel (the text does not say which) the second mishna speaks of a pit already deepened, so digging it now is permitted. For the other the manure pile shows he means only to bury manure, not to hoe the field, so it too is permitted. -/
namespace Talmud.DeepenedPitOrManurePile
open Catalog

def words : List String := ["ר'", "זירא", "ור'", "אבא", "בר", "ממל", "חד", "אמר", "כגון", "שהעמיק", "וחד", "אמר", "זיבלו", "מוכיח", "עליו:"]

abbrev permittedDig (deepenedBefore manurePile : Bool) : Bool := deepenedBefore || manurePile

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["ר'", "זירא"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 2).take 4 = ["ור'", "אבא", "בר", "ממל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 8).take 2 = ["כגון", "שהעמיק"]) ∧
    (permittedDig true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 12).take 3 = ["זיבלו", "מוכיח", "עליו:"]) ∧
    (permittedDig d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DeepenedPitOrManurePile
