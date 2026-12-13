import VerifiedTalmud.Catalog
/-! 37b:6–8. TEXTUAL STRUCTURE Parse the last two categories in Isaac’s account of the tradition from Moses. -/
namespace Talmud.ReadWrittenPair
open Catalog

def line : List String := ["אמר", "רבי", "יצחק", "מקרא", "סופרים", "ועיטור", "סופרים", "וקריין", "ולא", "כתיבן", "וכתיבן", "ולא", "קריין", "הלכה", "למשה", "מסיני"]

def parse (words : List String) : Option (Bool × Bool) :=
  if words = ["וקריין","ולא","כתיבן"] then some (true,false) else
  if words = ["וכתיבן","ולא","קריין"] then some (false,true) else none

def categories (p : Person) :=
  if p = «rabbi-yitzhak» then [parse ((line.drop 7).take 3),parse ((line.drop 10).take 3)] else []

theorem opposite (r w : Bool) :
    some (r,w) ∈ categories «rabbi-yitzhak» ↔ r ≠ w := by cases r <;> cases w <;> decide

theorem attribution :
    line[14]? = some "למשה" ∧ categories «rabbi-yitzhak» = [some (true,false),some (false,true)] := by decide

end Talmud.ReadWrittenPair
