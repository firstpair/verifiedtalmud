import VerifiedTalmud.Catalog
/-! 28b:13. The first flag asks about purchase with second-tithe money, the second about food impurity. Rabbi Yehuda: it is like wood in all respects except that it may be bought with tithe money. The first tanna says heart of palm is bought with tithe money and is not susceptible to food impurity. The two rules agree in every case, so the Gemara asks what Rabbi Yehuda adds. -/
namespace Talmud.HeartOfPalmIsLikeWood
open Catalog

def words : List String := ["אמר", "מר", "רבי", "יהודה", "אומר", "קור", "הרי", "הוא", "כעץ", "לכל", "דבריו", "אלא", "שניקח", "בכסף", "מעשר", "היינו", "תנא", "קמא"]

abbrev kurAsFood (forTitheMoney forFoodImpurity : Bool) : Bool := forTitheMoney && !forFoodImpurity
abbrev firstTannaKur (forTitheMoney forFoodImpurity : Bool) : Bool := forTitheMoney && !forFoodImpurity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 10 = ["קור", "הרי", "הוא", "כעץ", "לכל", "דבריו", "אלא", "שניקח", "בכסף", "מעשר"]) ∧
    (kurAsFood true false = true ∧ kurAsFood false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 3 = ["היינו", "תנא", "קמא"]) ∧
    (kurAsFood a b = firstTannaKur a b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HeartOfPalmIsLikeWood
