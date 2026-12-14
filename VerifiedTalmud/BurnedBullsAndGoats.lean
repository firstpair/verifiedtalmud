import VerifiedTalmud.Catalog
/-! 82a:9–11. Bulls that are burned and goats that are burned. An ordinary sin offering whose blood was brought inside; he derives its disqualification from another verse. -/
namespace Talmud.BurnedBullsAndGoats
open Catalog

def paragraph9 : List String := ["וסבר", "רבי", "יוסי", "הגלילי", "האי", "קרא", "להכי", "הוא", "דאתא", "והתניא", "רבי", "יוסי", "הגלילי", "אומר", "(לפי", "שמצינו)", "כל", "הענין", "כולו", "אינו", "מדבר", "אלא", "בפרים", "הנשרפים", "ושעירים", "הנשרפים"]
def paragraph10 : List String := ["לשרוף", "פסוליהן", "אבית", "הבירה", "ולעמוד", "בלא", "תעשה", "על", "אכילתו"]
def paragraph11 : List String := ["אמרו", "לו", "חטאת", "שנכנס", "דמה", "לפני", "ולפנים", "מנין", "אמר", "להם", "(ויקרא", "י,", "יח)", "הן", "לא", "הובא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev disqualified (bloodBroughtInside outerSinOffering : Bool) := bloodBroughtInside && outerSinOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 2).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (bulls goats : Nat) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 19).take 7 = ["אינו", "מדבר", "אלא", "בפרים", "הנשרפים", "ושעירים", "הנשרפים"]) ∧
    (bulls = 1 → goats = 1 → bulls + goats = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 37).take 6 = ["חטאת", "שנכנס", "דמה", "לפני", "ולפנים", "מנין"]) ∧
    (disqualified true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BurnedBullsAndGoats
