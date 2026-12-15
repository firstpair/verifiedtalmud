import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 111a:1–2. The first flag marks a prohibition from the liver’s blood, the second one from its fat. If the fat alone forbids the other food, it is forbidden whatever the blood does; the question is which reason applies. The flags mark that the dish was served to Sages and that they ate it. He, with Yannai son of Rabbi Ammi, ate such a dish at the house of Yehuda son of Rabbi Shimon ben Pazi, which shows it is permitted. Rabbi Ammi is named only as Yannai’s father. -/
namespace Talmud.LiverAtTheHouseOfYehuda
open Catalog

def paragraph1 : List String := ["ומשום", "שמנוניתא", "משום", "דמא", "מאי"]
def paragraph2 : List String := ["כי", "הדר", "סליק", "אשכחיה", "לר'", "זריקא", "אמר", "ליה", "האי", "נמי", "לא", "תבעי", "לך", "דאנא", "וינאי", "בריה", "דרבי", "אמי", "איקלען", "לבי", "יהודה", "בריה", "דר'", "שמעון", "בן", "פזי", "וקריבו", "לן", "קניא", "בקופיה", "ואכלנא"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidsOther (byBlood byFat : Bool) : Bool := byBlood || byFat
abbrev evidencePermits (served eaten : Bool) : Bool := served && eaten

def inPassage (p : Person) : Bool :=
  if p = «rabbi-zerika» then decide ((words.drop 10).take 1 = ["זריקא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 22).take 1 = ["אמי"]) else
  if p = «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» then decide ((words.drop 25).take 2 = ["יהודה", "בריה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     (words.drop 0).take 5 = ["ומשום", "שמנוניתא", "משום", "דמא", "מאי"]) ∧
    (forbidsOther b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     (words.drop 31).take 5 = ["וקריבו", "לן", "קניא", "בקופיה", "ואכלנא"]) ∧
    (evidencePermits true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LiverAtTheHouseOfYehuda
