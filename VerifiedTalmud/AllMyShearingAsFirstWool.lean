import VerifiedTalmud.Catalog
/-! 136b:8–10. The first flag marks designating the whole lot, the second a gift compared to teruma, which needs a visible remainder. All of it as teruma is void. The baraita that voids it follows Rabbi Il’ai (the Tanna), who compares first wool to teruma; the mishna that upholds it follows the Rabbis, who do not. -/
namespace Talmud.AllMyShearingAsFirstWool
open Catalog

def paragraph8 : List String := ["אי", "מה", "תרומה", "בעינן", "ראשית", "ששיריה", "ניכרין", "אף", "ראשית", "הגז", "ששיריה", "ניכרין", "אין"]
def paragraph9 : List String := ["והתנן", "האומר", "כל", "גרני", "תרומה", "וכל", "עיסתי", "חלה", "לא", "אמר", "כלום", "הא", "כל", "גזיי", "ראשית", "דבריו", "קיימין", "ותניא", "אידך", "לא", "אמר", "כלום"]
def paragraph10 : List String := ["אלא", "לאו", "שמע", "מינה", "הא", "רבי", "אלעאי", "והא", "רבנן", "שמע", "מינה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev validDesignation (wholeLot likeTeruma : Bool) : Bool := !(wholeLot && likeTeruma)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 40).take 2 = ["רבי", "אלעאי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 14).take 10 = ["האומר", "כל", "גרני", "תרומה", "וכל", "עיסתי", "חלה", "לא", "אמר", "כלום"]) ∧
    (validDesignation true true = false ∧ validDesignation false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 39).take 5 = ["הא", "רבי", "אלעאי", "והא", "רבנן"]) ∧
    (validDesignation w false = true ∧ validDesignation true true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AllMyShearingAsFirstWool
