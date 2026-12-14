import VerifiedTalmud.Catalog
/-! 119b:21–24. The first flag marks an offering consecrated for a small bama and the second that it was offered on the great bama. In the first version an offering of the small bama offered on the great bama has the division; great-bama offerings are assumed to be offered there. In the second version only great-bama offerings offered on the great bama have the division; a small-bama offering never has it even if offered on the great bama. Rabba’s objection from the breast and thigh is not modeled. -/
namespace Talmud.PartitionOnTheGreatBama
open Catalog

def paragraph21 : List String := ["אמר", "רמי", "בר", "חמא", "לא", "שנו", "אלא", "בקדשי", "במה", "קטנה", "והקריבום", "בבמה", "קטנה", "אבל", "בקדשי", "במה", "קטנה", "דקרבינהו", "בבמה", "גדולה", "יש", "חיצוי"]
def paragraph22 : List String := ["מותיב", "רבה", "חזה", "ושוק", "תרומת", "לחמי", "תודה", "נוהגין", "בקדשי", "במה", "גדולה", "ואין", "נוהגין", "בקדשי", "במה", "קטנה", "אימא", "נוהגין", "בבמה", "גדולה", "ואין", "נוהגין", "בבמה", "קטנה"]
def paragraph23 : List String := ["איכא", "דאמרי", "אמר", "רמי", "בר", "חמא", "לא", "שנו", "אלא", "בקדשי", "במה", "גדולה", "והקריבן", "בבמה", "גדולה", "אבל", "בקדשי", "במה", "קטנה", "אף", "על", "גב", "דקרבינהו", "בבמה", "גדולה", "אין", "חיצוי"]
def paragraph24 : List String := ["לימא", "מסייע", "ליה", "חזה", "ושוק", "ותרומת", "לחמי", "תודה", "נוהגין", "בקדשי", "במה", "גדולה", "ואין", "נוהגין", "בקדשי", "במה", "קטנה"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
abbrev partitionFirst (smallBamaOffering offeredOnGreat : Bool) := !smallBamaOffering || offeredOnGreat
abbrev partitionSecond (smallBamaOffering offeredOnGreat : Bool) := !smallBamaOffering && offeredOnGreat

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 22).take 2 = ["מותיב", "רבה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 13).take 9 = ["אבל", "בקדשי", "במה", "קטנה", "דקרבינהו", "בבמה", "גדולה", "יש", "חיצוי"]) ∧
    (partitionFirst true g = g ∧ partitionFirst false true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 65).take 8 = ["אף", "על", "גב", "דקרבינהו", "בבמה", "גדולה", "אין", "חיצוי"]) ∧
    (partitionSecond true g = false ∧ partitionSecond false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.PartitionOnTheGreatBama
