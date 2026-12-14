import VerifiedTalmud.Catalog
/-! 122b:17–18. The flags mark sewing and trampling. Rabbi Ḥiyya teaches it is pure once sewn, even without trampling. The flags mark sewing and trampling. Sewing nullifies the ear as flesh; skin merely spread needs to be trampled. -/
namespace Talmud.DonkeyEarSewnOnABasket
open Catalog

def paragraph17 : List String := ["וכולן", "שעיבדן", "[וכו']:", "הילך", "אין", "לא", "הילך", "לא", "והא", "תני", "ר'", "חייא", "אוזן", "חמור", "שטלאה", "לקופתו", "טהורה", "טלאה", "אע\"ג", "דלא", "הילך"]
def paragraph18 : List String := ["לא", "טלאה", "הילך", "אין", "לא", "הילך", "לא"]

def words : List String := paragraph17 ++ paragraph18
abbrev pureEar (sewn walkedOn : Bool) := sewn || walkedOn
abbrev stillFlesh (sewn walkedOn : Bool) := !sewn && !walkedOn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 11).take 2 = ["חייא", "אוזן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 12).take 5 = ["אוזן", "חמור", "שטלאה", "לקופתו", "טהורה"]) ∧
    (pureEar true w = true ∧ pureEar false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 21).take 7 = ["לא", "טלאה", "הילך", "אין", "לא", "הילך", "לא"]) ∧
    (stillFlesh false false = true ∧ stillFlesh true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DonkeyEarSewnOnABasket
