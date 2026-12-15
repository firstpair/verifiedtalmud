import VerifiedTalmud.Catalog
/-! 28a:1–2. The flags mark Rabbi Elazar’s view and that the woman died in childbirth. On the first view only a woman who died in childbirth may not be set down. The flag marks that the deceased is a woman. Rabbi Elazar (ben Pedat, the Amora of the Gemara) forbids setting down the bier of any woman, from Miriam, who “died there and was buried there”: burial close to death. -/
namespace Talmud.BiersOfWomenInTheStreet
open Catalog

def paragraph1 : List String := ["אלא", "חיה", "אבל", "שאר", "נשים", "מניחין"]
def paragraph2 : List String := ["ר'", "אלעזר", "אמר", "אפילו", "שאר", "הנשים", "דכתיב", "(במדבר", "כ,", "א)", "ותמת", "שם", "מרים", "ותקבר", "שם", "סמוך", "למיתה", "קבורה"]

def words : List String := paragraph1 ++ paragraph2
abbrev bierSetDown (elazarView childbirth : Bool) : Bool := !childbirth && !elazarView
abbrev forbidsAll (p : Person) (woman : Bool) : Bool := decide (p = «rabbi-elazar-b-pedat») && woman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 2 = ["ר'", "אלעזר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 6 = ["אלא", "חיה", "אבל", "שאר", "נשים", "מניחין"]) ∧
    (bierSetDown false c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 6 = ["ר'", "אלעזר", "אמר", "אפילו", "שאר", "הנשים"]) ∧
    (forbidsAll «rabbi-elazar-b-pedat» w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BiersOfWomenInTheStreet
