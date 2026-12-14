import VerifiedTalmud.Catalog
/-! 74a:7–8. He is forbidden second tithe and permitted teruma; the flags mark the food. It follows Rabbi Akiva, who includes the uncircumcised with the impure, and the impure are forbidden tithe as well as teruma. -/
namespace Talmud.UncircumcisedAndTheMournersTithe
open Catalog

def paragraph7 : List String := ["ת\"ש", "אונן", "אסור", "במעשר", "ומותר", "בתרומה", "ובפרה", "טבול", "יום", "אסור", "בתרומה", "ומותר", "בפרה", "ובמעשר", "מחוסר", "כפורים", "אסור", "בפרה", "ומותר", "בתרומה", "ובמעשר", "ואם", "איתא", "ניתני", "ערל", "אסור", "בתרומה", "ומותר", "בפרה", "ובמעשר"]
def paragraph8 : List String := ["האי", "תנא", "דבי", "רבי", "עקיבא", "היא", "דמרבי", "ליה", "לערל", "כטמא", "דתניא", "רבי", "עקיבא", "אומר", "(ויקרא", "כב,", "ד)", "איש", "איש", "לרבות", "את", "הערל"]

def words : List String := paragraph7 ++ paragraph8
abbrev onenForbidden (tithe teruma : Bool) := tithe
abbrev arelAsImpure (teruma tithe : Bool) := teruma || tithe

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 34).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 5 = ["אונן", "אסור", "במעשר", "ומותר", "בתרומה"]) ∧
    (onenForbidden true false = true ∧ onenForbidden false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 49).take 3 = ["לרבות", "את", "הערל"]) ∧
    (arelAsImpure false true = true ∧ arelAsImpure false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UncircumcisedAndTheMournersTithe
