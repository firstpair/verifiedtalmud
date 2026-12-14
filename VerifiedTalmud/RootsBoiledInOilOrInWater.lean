import VerifiedTalmud.Catalog
/-! 5a:29. The first flag says the ruling follows Rabbi Yosei, the second that the roots were boiled in water. Rabbi Yehuda says the roots were boiled in the oil itself. Rabbi Yosei objects that the oil would not even suffice to smear the roots: they were boiled in water and the oil floated on top. Each view accepts exactly its own method. -/
namespace Talmud.RootsBoiledInOilOrInWater
open Catalog

def words : List String := ["ת\"ר", "שמן", "המשחה", "שעשה", "משה", "במדבר", "משלקו", "העיקרין", "דברי", "ר'", "יהודה", "א\"ל", "רבי", "יוסי", "והלא", "לסוך", "העיקרין", "אינו", "סיפק", "כיצד", "עושה", "הביאו", "העיקרין", "ושלקום", "במים", "והציף", "עליהן", "שמן", "המשחה", "וקלט", "את", "הריח", "וקיפחו"]

abbrev validMethod (yoseiView inWater : Bool) : Bool := if yoseiView then inWater else !inWater

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 4).take 1 = ["משה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 7 = ["שמן", "המשחה", "שעשה", "משה", "במדבר", "משלקו", "העיקרין"]) ∧
    (validMethod false false = true ∧ validMethod false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 4 = ["הביאו", "העיקרין", "ושלקום", "במים"]) ∧
    (validMethod a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RootsBoiledInOilOrInWater
