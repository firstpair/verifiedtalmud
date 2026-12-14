import VerifiedTalmud.Catalog
/-! 15b:16–18. A true flag takes the second view. The case concerns meat made impure by liquids that touched a creeping animal. For him the power of liquids to render other things impure is biblical. -/
namespace Talmud.LiquidImpuritySource
open Catalog

def paragraph16 : List String := ["א\"ר", "ירמיה", "הכא", "בבשר", "שנטמא", "במשקין", "שנטמאו", "מחמת", "שרץ", "ואזדא", "ר\"מ", "לטעמיה", "ורבי", "יוסי", "לטעמיה"]
def paragraph17 : List String := ["ר\"מ", "לטעמיה", "דאמר", "טומאת", "משקין", "לטמא", "אחרים", "דרבנן"]
def paragraph18 : List String := ["ור'", "יוסי", "לטעמיה", "דאמר", "טומאת", "משקין", "לטמא", "אחרים", "דאוריי'", "דתניא"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev biblical (yoseView : Bool) := yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 1 = ["ירמיה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 13).take 1 = ["יוסי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 6 = ["בבשר", "שנטמא", "במשקין", "שנטמאו", "מחמת", "שרץ"]) ∧
    (biblical a = biblical b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 25).take 8 = ["לטעמיה", "דאמר", "טומאת", "משקין", "לטמא", "אחרים", "דאוריי'", "דתניא"]) ∧
    (biblical true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LiquidImpuritySource
