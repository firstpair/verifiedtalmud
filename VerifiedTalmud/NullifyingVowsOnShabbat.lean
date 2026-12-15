import VerifiedTalmud.Catalog
/-! 46b:4. The first flag marks a husband nullifying his wife’s vow, the second a request to a Sage for a vow needed for Shabbat. A husband may nullify; a Sage may dissolve only vows needed for Shabbat. The first flag marks that the husband might not attend to her, the second that nullification is allowed. On the reasoning being challenged, one would have to say: who knows if the husband will attend to her; yet the mishna allows it. -/
namespace Talmud.NullifyingVowsOnShabbat
open Catalog

def words : List String := ["מתיב", "רמי", "בר", "חמא", "מפירין", "נדרים", "בשבת", "[ונשאלין", "לנדרים", "שהן]", "לצורך", "השבת", "ואמאי", "לימא", "מי", "יימר", "דמיזדקק", "לה", "בעל"]

abbrev mayActOnShabbat (husbandNullifies forShabbat : Bool) : Bool := husbandNullifies || forShabbat
abbrev objection (husbandMightNotAttend nullifyAllowed : Bool) : Bool := husbandMightNotAttend && nullifyAllowed

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["מתיב", "רמי", "בר", "חמא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 4).take 3 = ["מפירין", "נדרים", "בשבת"]) ∧
    (mayActOnShabbat true f = true ∧ mayActOnShabbat false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (n : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 14).take 5 = ["מי", "יימר", "דמיזדקק", "לה", "בעל"]) ∧
    (objection true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NullifyingVowsOnShabbat
