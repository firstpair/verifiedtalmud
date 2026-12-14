import VerifiedTalmud.Catalog
/-! 101a:8–10. The flags mark an impure eater and food that was still pure. He is liable only for pure food; impure food is exempt. The first flag marks a body that became impure before the meat did, the second impure meat. When the body was impure first, the prohibition with excision came first and all agree he is liable; meat impure first is the disputed case. -/
namespace Talmud.ImpureEatingImpureOffering
open Catalog

def paragraph8 : List String := ["רבי", "יוסי", "הגלילי", "אומר", "טמא", "שאכל", "את", "הטהור", "חייב", "טמא", "שאכל", "את", "הטמא", "פטור", "שלא", "אכל", "אלא", "דבר", "טמא"]
def paragraph9 : List String := ["אמרו", "לו", "אף", "טמא", "שאכל", "את", "הטהור", "כיון", "שנגע", "בו", "טמאהו"]
def paragraph10 : List String := ["שפיר", "קא", "אמרי", "ליה", "רבנן", "לר'", "יוסי", "הגלילי", "ואמר", "רבא", "בנטמא", "הגוף", "ואח\"כ", "נטמא", "בשר", "כולי", "עלמא", "לא", "פליגי", "דחייב", "דאיסור", "כרת", "קדים"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev liableImpure (personImpure foodPure : Bool) := personImpure && foodPure
abbrev liableOrder (bodyFirst meatImpure : Bool) := bodyFirst || !meatImpure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 0).take 4 = ["רבי", "יוסי", "הגלילי", "אומר"]) else
  if p = «rava» then decide ((words.drop 38).take 3 = ["ואמר", "רבא", "בנטמא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 10 = ["טמא", "שאכל", "את", "הטהור", "חייב", "טמא", "שאכל", "את", "הטמא", "פטור"]) ∧
    (liableImpure true true = true ∧ liableImpure i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rava» = true ∧
     (words.drop 45).take 8 = ["כולי", "עלמא", "לא", "פליגי", "דחייב", "דאיסור", "כרת", "קדים"]) ∧
    (liableOrder true m = true ∧ liableOrder false true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ImpureEatingImpureOffering
