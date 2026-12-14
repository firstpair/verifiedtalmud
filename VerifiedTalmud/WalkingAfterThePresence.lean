import VerifiedTalmud.Catalog
/-! 14a:3. The flags record a literal reading of the command to walk after the Lord and the verse that calls Him a consuming fire. The same flags. The answer, to follow His attributes, comes in the next paragraph. -/
namespace Talmud.WalkingAfterThePresence
open Catalog

def words : List String := ["ואמר", "רבי", "חמא", "ברבי", "חנינא", "מאי", "דכתיב", "(דברים", "יג,", "ה)", "אחרי", "ה'", "אלהיכם", "תלכו", "וכי", "אפשר", "לו", "לאדם", "להלך", "אחר", "שכינה", "והלא", "כבר", "נאמר", "(דברים", "ד,", "כד)", "כי", "ה'", "אלהיך", "אש", "אוכלה", "הוא"]

abbrev canWalkBehind (literal consumingFire : Bool) := !(literal && consumingFire)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 1).take 4 = ["רבי", "חמא", "ברבי", "חנינא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 14).take 7 = ["וכי", "אפשר", "לו", "לאדם", "להלך", "אחר", "שכינה"]) ∧
    (canWalkBehind true f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 30).take 3 = ["אש", "אוכלה", "הוא"]) ∧
    (canWalkBehind l true = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.WalkingAfterThePresence
