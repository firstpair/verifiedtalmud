import VerifiedTalmud.Catalog
/-! 83a:1. Rabba adds Rabbi Yosei HaGelili to the tanna’im who hold this view. Rabbi Yosei HaGelili is written in abbreviation and is left unnamed. The first flag marks the burnt bulls and goats, the second a disqualified offering. The whole passage speaks only of them: to burn them when disqualified and to forbid eating them. -/
namespace Talmud.RabbaAddsTheGalilean
open Catalog

def words : List String := ["רבה", "מוסיף", "אף", "ר\"י", "הגלילי", "דתניא", "ריה\"ג", "אומר", "כל", "הענין", "כולו", "אינו", "מדבר", "אלא", "בפרים", "הנשרפים", "ובשעירי'", "הנשרפין", "לשרוף", "פסוליהן", "אבית", "הבירה", "וליתן", "לא", "תעשה", "על", "אכילתן"]

abbrev mustBurn (burntOffering disqualified : Bool) : Bool := burntOffering && disqualified
abbrev adder : Person := «rabbah-b-nachmani»

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 3 = ["רבה", "מוסיף", "אף"]) ∧
    (adder = «rabbah-b-nachmani») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 11).take 5 = ["אינו", "מדבר", "אלא", "בפרים", "הנשרפים"]) ∧
    (mustBurn true true = true ∧ mustBurn false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RabbaAddsTheGalilean
