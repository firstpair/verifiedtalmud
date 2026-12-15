import VerifiedTalmud.Catalog
/-! 49b:15. The question distinguishes two fats on the abomasum, the ḥimtza and the bar ḥimtza. Rav Naḥman asks how the residents of Eretz Yisrael could eat a fat that is treated as forbidden in Babylonia. The first flag marks that they eat it, the second that it is avoided here. -/
namespace Talmud.HimtzaAndBarHimtza
open Catalog

def words : List String := ["הי", "חימצא", "והי", "בר", "חימצא", "ת\"ש", "דאמר", "רב", "נחמן", "אינהו", "מיכל", "אכלי"]

abbrev fatTerms : Nat := 2
abbrev puzzling (theyEat weAbstain : Bool) : Bool := theyEat && weAbstain

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 7).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 5 = ["הי", "חימצא", "והי", "בר", "חימצא"]) ∧
    (fatTerms = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 9).take 3 = ["אינהו", "מיכל", "אכלי"]) ∧
    (puzzling true true = true ∧ puzzling e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.HimtzaAndBarHimtza
