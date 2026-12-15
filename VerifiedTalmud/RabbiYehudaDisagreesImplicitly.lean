import VerifiedTalmud.Catalog
/-! 43b:1–3. Abaye answers the question “and Rabbi Yehuda does not disagree”: by Ulla’s principle Rabbi Yehuda disagrees by implication. The first flag marks one who immersed today, the second one still impure. “The pure one” implies he was impure, so one who immersed today is fit; one still impure who has not immersed is not. -/
namespace Talmud.RabbiYehudaDisagreesImplicitly
open Catalog

def paragraph1 : List String := ["ולא", "פליג", "רבי", "יהודה"]
def paragraph2 : List String := ["אמר", "אביי", "כיון", "דאמר", "מר", "משמע", "מוציא", "מיד", "משמע", "ומשמע", "ממילא", "פליג"]
def paragraph3 : List String := ["(במדבר", "יט,", "יט)", "והזה", "הטהור", "על", "הטמא", "טהור", "מכלל", "שהוא", "טמא", "לימד", "על", "טבול", "יום", "שכשר", "בפרה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev disagreesImplicitly (p : Person) : Bool := decide (p = «rabbi-yehudah-b-ilai»)
abbrev fitForHeifer (tevulYom impure : Bool) : Bool := !impure || tevulYom

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רבי", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 5).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 12 = ["אמר", "אביי", "כיון", "דאמר", "מר", "משמע", "מוציא", "מיד", "משמע", "ומשמע", "ממילא", "פליג"]) ∧
    (disagreesImplicitly «rabbi-yehudah-b-ilai» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 27).take 6 = ["לימד", "על", "טבול", "יום", "שכשר", "בפרה"]) ∧
    (fitForHeifer true i = true ∧ fitForHeifer false true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RabbiYehudaDisagreesImplicitly
