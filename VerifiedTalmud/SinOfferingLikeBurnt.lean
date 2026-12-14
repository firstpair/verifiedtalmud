import VerifiedTalmud.Catalog
/-! 15b:2. A true flag marks the sin offering and a false flag the burnt offering in the verse about the returnees. Rav Yehuda in Shmuel’s name dates the idolatry atoned for to the days of Zedekiah. The model records only the comparison of the offerings. -/
namespace Talmud.SinOfferingLikeBurnt
open Catalog

def words : List String := ["וחטאת", "מי", "קרבה", "עולה", "אמר", "רבא", "כי", "עולה", "מה", "עולה", "אינה", "נאכלת", "אף", "חטאת", "אינה", "נאכלת", "שהיה", "רבי", "יוסי", "אומר", "על", "עבודה", "זרה", "הביאום", "ואמר", "רב", "יהודה", "אמר", "שמואל", "על", "עבודה", "זרה", "שעשו", "בימי", "צדקיהו"]

abbrev eaten (_sinOffering : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 1 = ["רבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 1 = ["יוסי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 26).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 28).take 1 = ["שמואל"]) else
  if p = «zedekiah» then decide ((words.drop 34).take 1 = ["צדקיהו"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «zedekiah» = true ∧
     (words.drop 8).take 8 = ["מה", "עולה", "אינה", "נאכלת", "אף", "חטאת", "אינה", "נאכלת"]) ∧
    (eaten a = eaten b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «zedekiah» = true ∧
     (words.drop 29).take 6 = ["על", "עבודה", "זרה", "שעשו", "בימי", "צדקיהו"]) ∧
    ((eaten a || eaten b) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SinOfferingLikeBurnt
