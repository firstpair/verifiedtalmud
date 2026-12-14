import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 131b:20–22. The first flag marks someone of priestly family and the second a woman. Ulla gave the gifts to a priest’s daughter, treating priestly family as decisive whatever the sex. The first flag marks a priest and the second a woman. A priestess’s meal offering is eaten while a priest’s is burned whole, so Rava argues priest and priestess are not one class. -/
namespace Talmud.GiftsGivenToAPriestess
open Catalog

def paragraph20 : List String := ["דרש", "מרימר", "הלכתא", "כוותיה", "דרב", "והלכתא", "כוותיה", "דרב", "חסדא"]
def paragraph21 : List String := ["עולא", "הוה", "יהיב", "מתנתא", "לכהנתא", "איתיביה", "רבא", "לעולא", "מנחת", "כהנת", "נאכלת", "מנחת", "כהן", "אינה", "נאכלת"]
def paragraph22 : List String := ["ואי", "אמרת", "כהן", "ואפילו", "כהנת", "והכתיב", "(ויקרא", "ו,", "טז)", "וכל", "מנחת", "כהן", "כליל", "תהיה", "לא", "תאכל", "אמר", "ליה", "רבי"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev mayReceive (priestly female : Bool) := priestly
abbrev mealEaten (priest female : Bool) := !priest || female

def inPassage (p : Person) : Bool :=
  if p = «mareimar» then decide ((words.drop 0).take 2 = ["דרש", "מרימר"]) else
  if p = «rav» then decide ((words.drop 3).take 2 = ["כוותיה", "דרב"]) else
  if p = «rav-chisda» then decide ((words.drop 7).take 2 = ["דרב", "חסדא"]) else
  if p = «ulla» then decide ((words.drop 9).take 2 = ["עולא", "הוה"]) else
  if p = «rava» then decide ((words.drop 14).take 2 = ["איתיביה", "רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «mareimar» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["עולא", "הוה", "יהיב", "מתנתא", "לכהנתא"]) ∧
    (mayReceive true f = true ∧ mayReceive false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «mareimar» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 7 = ["וכל", "מנחת", "כהן", "כליל", "תהיה", "לא", "תאכל"]) ∧
    (mealEaten true f = f ∧ mealEaten false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.GiftsGivenToAPriestess
