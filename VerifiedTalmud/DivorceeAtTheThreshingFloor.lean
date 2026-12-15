import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 86a:11–12. The first flag marks the reason of seclusion, the second a divorced Levite’s daughter. On the seclusion reason she is barred; on the divorcee reason a divorced Levite’s daughter would not be, since she eats tithe. The first flag says she may eat, the second marks the decree because of an Israelite divorcee. The decree withholds it anyway. -/
namespace Talmud.DivorceeAtTheThreshingFloor
open Catalog

def paragraph11 : List String := ["מר", "בריה", "דרבנא", "אמר", "לומר", "שאין", "חולקין", "לה", "מעשר", "בבית", "הגרנות", "הניחא", "למאן", "דאמר", "משום", "ייחוד", "אלא", "למאן", "דאמר", "משום", "גרושה", "גרושה", "בת", "לוי", "מי", "לא", "אכלה", "במעשר"]
def paragraph12 : List String := ["וליטעמיך", "גרושה", "בת", "כהן", "מי", "לא", "אכלה", "בתרומה", "אלא", "גזירה", "משום", "גרושה", "בת", "ישראל"]

def words : List String := paragraph11 ++ paragraph12
abbrev barredFromFloor (yichudReason divorcedLevite : Bool) : Bool := yichudReason || !divorcedLevite
abbrev givenAtFloor (mayEat decree : Bool) : Bool := mayEat && !decree

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rabbana» then decide ((words.drop 0).take 3 = ["מר", "בריה", "דרבנא"]) else
  false

theorem textualCase  :
    (inPassage «mar-b-rabbana» = true ∧
     (words.drop 4).take 7 = ["לומר", "שאין", "חולקין", "לה", "מעשר", "בבית", "הגרנות"]) ∧
    (barredFromFloor true true = true ∧ barredFromFloor false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «mar-b-rabbana» = true ∧
     (words.drop 36).take 6 = ["אלא", "גזירה", "משום", "גרושה", "בת", "ישראל"]) ∧
    (givenAtFloor e true = false ∧ givenAtFloor true false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DivorceeAtTheThreshingFloor
