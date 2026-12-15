import VerifiedTalmud.Catalog
/-! 68b:7–8. The flags mark Rabbi Yehoshua’s view and the festive eating itself. Rabbi Yehoshua follows his own reasoning that rejoicing on a Festival is also a mitzva; for Rabbi Eliezer it is optional. The number is the length of the day in any unit. Rabbi Eliezer has one either eat and drink or study the whole day; Rabbi Yehoshua gives half to eating and drinking and half to the study hall. -/
namespace Talmud.HalfTheFestivalForStudy
open Catalog

def paragraph7 : List String := ["א\"ר", "אליעזר", "ומה", "אם", "שחיטה", "וכו':", "ר'", "יהושע", "לטעמיה", "דאמר", "שמחת", "י\"ט", "נמי", "מצוה", "היא"]
def paragraph8 : List String := ["דתניא", "ר'", "אליעזר", "אומר", "אין", "לו", "לאדם", "בי\"ט", "אלא", "או", "אוכל", "ושותה", "או", "יושב", "ושונה", "ר'", "יהושע", "אומר", "חלקהו", "חציו", "לאכילה", "ושתיה", "וחציו", "לבית", "המדרש"]

def words : List String := paragraph7 ++ paragraph8
abbrev festivalMealIsMitzva (yehoshuaView eating : Bool) := !eating || yehoshuaView
abbrev yehoshuaEatingShare (day : Nat) : Nat := day / 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 2 = ["ר'", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 6).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase (v e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 4 = ["ר'", "יהושע", "לטעמיה", "דאמר"]) ∧
    (festivalMealIsMitzva true e = true ∧ festivalMealIsMitzva false true = false ∧ festivalMealIsMitzva v false = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases e <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 33).take 7 = ["חלקהו", "חציו", "לאכילה", "ושתיה", "וחציו", "לבית", "המדרש"]) ∧
    (yehoshuaEatingShare (2 * n) = n ∧ yehoshuaEatingShare (2 * n) + yehoshuaEatingShare (2 * n) = 2 * n) := by
  refine ⟨by decide, ?_⟩
  unfold yehoshuaEatingShare
  omega

end Talmud.HalfTheFestivalForStudy
