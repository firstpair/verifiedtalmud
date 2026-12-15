import VerifiedTalmud.Catalog
/-! 38b:10–11. The first flag marks thanks-offering loaves or nazirite wafers, the second the great public altar at Nov and Givon. Since the Gemara did not exclude them for not being eaten in every habitation, they were eaten there. The first flag marks loaves he made for himself, the second loaves made to sell in the market. Loaves made for himself do not fulfill the obligation; those made for the market do. Rabbi Ilai is rabbi-ilai-(i), Rabbi Eliezer is ben Hyrcanus and Rabbi Yehoshua is ben Ḥananya, the Tanna pair. -/
namespace Talmud.ThanksLoavesSoldInTheMarket
open Catalog

def paragraph10 : List String := ["אמר", "ריש", "לקיש", "זאת", "אומרת", "חלות", "תודה", "ורקיקי", "נזיר", "נאכלין", "בנוב", "וגבעון"]
def paragraph11 : List String := ["תניא", "אמר", "ר'", "אילעאי", "שאלתי", "את", "ר'", "אליעזר", "מהו", "שיצא", "אדם", "בחלות", "תודה", "ורקיקי", "נזיר", "אמר", "לי", "לא", "שמעתי", "באתי", "ושאלתי", "לפני", "ר'", "יהושע", "אמר", "לי", "הרי", "אמרו", "חלות", "תודה", "ורקיקי", "נזיר", "שעשאן", "לעצמו", "אין", "אדם", "יוצא", "בהן", "למכור", "בשוק", "יוצא", "בהן"]

def words : List String := paragraph10 ++ paragraph11
abbrev eatenAtNov (thanksLoaves greatAltar : Bool) : Bool := thanksLoaves && greatAltar
abbrev fulfills (madeForSelf forMarket : Bool) : Bool := !madeForSelf && forMarket

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-ilai-(i)» then decide ((words.drop 15).take 1 = ["אילעאי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 19).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 35).take 1 = ["יהושע"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-ilai-(i)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 7 = ["חלות", "תודה", "ורקיקי", "נזיר", "נאכלין", "בנוב", "וגבעון"]) ∧
    (eatenAtNov true g = g ∧ eatenAtNov false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-ilai-(i)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 44).take 6 = ["שעשאן", "לעצמו", "אין", "אדם", "יוצא", "בהן"]) ∧
    (fulfills true m = false ∧ fulfills false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ThanksLoavesSoldInTheMarket
