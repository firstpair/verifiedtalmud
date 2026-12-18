import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 29a:2–3. The flag marks beets that are only partly cooked. Count the heart and the eyes, then the bowels. -/
namespace Talmud.BeetsRawAndCooked
open Catalog

def paragraph2 : List String := ["איכא", "דאמרי", "אמר", "רב", "המנונא", "אין", "מערבין", "בתרדין", "חיין", "דאמר", "רב", "חסדא", "סילקא", "חייא", "קטיל", "גברא", "חייא", "והא", "קא", "חזינן", "דקא", "אכלי", "ולא", "מייתי", "התם", "בבשיל", "ולא", "בשיל"]
def paragraph3 : List String := ["אמר", "רב", "חסדא", "תבשיל", "של", "תרדין", "יפה", "ללב", "וטוב", "לעינים", "וכל", "שכן", "לבני", "מעיים", "אמר", "אביי", "והוא", "דיתיב", "אבי", "תפי", "ועביד", "תוך", "תוך"]

def words : List String := paragraph2 ++ paragraph3
abbrev harmful (halfCooked : Bool) := halfCooked

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 11).take 1 = ["חסדא"]) else
  if p = «abaye» then decide ((words.drop 43).take 1 = ["אביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((paragraph2.drop 3).take 2 = ["רב", "המנונא"]) else
  false

theorem textualCase (h : Bool) :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 4 = ["התם", "בבשיל", "ולא", "בשיל"]) ∧
    (harmful h = true ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b : Nat) :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 11 = ["תבשיל", "של", "תרדין", "יפה", "ללב", "וטוב", "לעינים", "וכל", "שכן", "לבני", "מעיים"]) ∧
    (a = 2 → b = 1 → a + b = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BeetsRawAndCooked
