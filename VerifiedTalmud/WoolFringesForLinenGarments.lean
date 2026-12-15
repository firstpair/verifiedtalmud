import VerifiedTalmud.Catalog
/-! 4b:13–14. The first flag marks fringes of the garment’s own kind, the second the verse “wool and linen”. On Rava’s inference alone, fringes of the same kind would be valid. The flags are as before. The verse teaches that wool fringes on linen, or linen on wool, are valid too. -/
namespace Talmud.WoolFringesForLinenGarments
open Catalog

def paragraph13 : List String := ["והא", "תנא", "דבי", "רבי", "ישמעאל", "לית", "ליה", "דרבא"]
def paragraph14 : List String := ["איצטריך", "סד\"א", "כי", "דיוקא", "דרבא", "הכנף", "מין", "כנף", "וה\"ק", "רחמנא", "עביד", "ליה", "צמר", "לצמר", "ופשתים", "לפשתים", "וכי", "עבידת", "צמר", "לצמר", "צבעיה", "אבל", "צמר", "לפשתים", "ופשתים", "לצמר", "לא", "כתב", "רחמנא", "צמר", "ופשתים", "דאפילו", "צמר", "לפשתים", "ופשתים", "לצמר"]

def words : List String := paragraph13 ++ paragraph14
abbrev fringeValid (sameKind woolAndLinenVerse : Bool) : Bool := sameKind || woolAndLinenVerse

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 2 = ["דיוקא", "דרבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 6 = ["עביד", "ליה", "צמר", "לצמר", "ופשתים", "לפשתים"]) ∧
    (fringeValid true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 39).take 5 = ["דאפילו", "צמר", "לפשתים", "ופשתים", "לצמר"]) ∧
    (fringeValid s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WoolFringesForLinenGarments
