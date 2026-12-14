import VerifiedTalmud.Catalog
/-! 8a:2–3. The first flag marks loaves gathered in a basket, the second that the ruling follows Rabbi Eliezer, as Rav Yehuda reports from Shmuel. It is ruled as halakha and Rabbi Elazar also stands with it. Rabbi Elazar is left unnamed because the text does not settle which Elazar is meant. -/
namespace Talmud.BasketCombinesForChalla
open Catalog

def paragraph2 : List String := ["וה\"נ", "מסתברא", "דתנן", "ר'", "אליעזר", "אומר", "אף", "הרודה", "ונותן", "לסל", "הסל", "מצרפן", "לחלה", "ואמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר\"א", "ש\"מ"]
def paragraph3 : List String := ["ומאי", "אולמיה", "דהאי", "מהאי", "משום", "דקאי", "רבי", "אלעזר", "כותיה"]

def words : List String := paragraph2 ++ paragraph3
abbrev combines (inBasket followsEliezer : Bool) : Bool := inBasket && followsEliezer
abbrev strongerExample (ruledHalakha supported : Bool) : Bool := ruledHalakha && supported

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 1 = ["אליעזר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 3 = ["הסל", "מצרפן", "לחלה"]) ∧
    (combines true true = true ∧ combines true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 25).take 5 = ["משום", "דקאי", "רבי", "אלעזר", "כותיה"]) ∧
    (strongerExample true true = true ∧ strongerExample true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BasketCombinesForChalla
