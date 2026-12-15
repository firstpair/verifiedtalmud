import VerifiedTalmud.Catalog
/-! 88a:6–7. The first flag marks a minor child or a Canaanite slave, the second their consent. For them he may act with or without consent; for adult children, Hebrew slaves or his wife only with consent. The first flag marks that guardians may slaughter for him, the second that the lamb is “for a household”. Rabbi Zeira derives from “a lamb for a household” that the guardians may act for the orphan in any case, so the ruling does not rest on retroactive clarification. He is the Amora Rabbi Zeira (rav-zera in the catalog). -/
namespace Talmud.LambForAHouseholdAndConsent
open Catalog

def paragraph6 : List String := ["יתום", "ששחטו", "עליו", "אפוטרופסין", "וכו':", "שמעת", "מינה", "יש", "ברירה", "א\"ר", "זירא", "(שמות", "יב,", "ג)", "שה", "לבית", "מ\"מ"]
def paragraph7 : List String := ["ת\"ר", "שה", "לבית", "מלמד", "שאדם", "מביא", "ושוחט", "על", "ידי", "בנו", "ובתו", "הקטנים", "ועל", "ידי", "עבדו", "ושפחתו", "הכנענים", "בין", "מדעתן", "בין", "שלא", "מדעתן", "אבל", "אינו", "שוחט", "על", "ידי", "בנו", "ובתו", "הגדולים", "ועל", "ידי", "עבדו", "ושפחתו", "העברים", "ועל", "יד", "אשתו", "אלא", "מדעתן"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayActFor (minorOrCanaanite consent : Bool) : Bool := minorOrCanaanite || consent
abbrev eatsWhereHeWishes (guardiansMayAct household : Bool) : Bool := guardiansMayAct && household

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 10).take 1 = ["זירא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 34).take 5 = ["בין", "מדעתן", "בין", "שלא", "מדעתן"]) ∧
    (mayActFor true c = true ∧ mayActFor false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 14).take 3 = ["שה", "לבית", "מ\"מ"]) ∧
    (eatsWhereHeWishes true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LambForAHouseholdAndConsent
