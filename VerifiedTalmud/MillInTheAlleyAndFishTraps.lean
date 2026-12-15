import VerifiedTalmud.Catalog
/-! 21b:4–5. The flags mark a fellow resident of the same alley and a competitor who cuts off his livelihood. Rav Huna lets the first prevent the second. The flags mark fish that scout ahead and a rule that protects the first trap. The baraita protects a trap as far as a fish runs, which Rabbah bar Rav Huna puts at a parasang; but fish scout out food, so the case is different. -/
namespace Talmud.MillInTheAlleyAndFishTraps
open Catalog

def paragraph4 : List String := ["אמר", "רב", "הונא", "האי", "בר", "מבואה", "דאוקי", "ריחיא", "ואתא", "בר", "מבואה", "חבריה", "וקמוקי", "גביה", "דינא", "הוא", "דמעכב", "עילויה", "דא\"ל", "קא", "פסקת", "ליה", "לחיותי"]
def paragraph5 : List String := ["לימא", "מסייע", "ליה", "מרחיקים", "מצודת", "הדג", "מן", "הדג", "כמלא", "ריצת", "הדג", "וכמה", "אמר", "רבה", "בר", "רב", "הונא", "עד", "פרסה", "שאני", "דגים", "דיהבי", "סייארא"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayBlock (sameAlley cutsLivelihood : Bool) := sameAlley && cutsLivelihood
abbrev supportsHuna (fishScout protects : Bool) := protects && !fishScout

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 36).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (a c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 14).take 9 = ["דינא", "הוא", "דמעכב", "עילויה", "דא\"ל", "קא", "פסקת", "ליה", "לחיותי"]) ∧
    (mayBlock true true = true ∧ mayBlock a false = false ∧ mayBlock false c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 42).take 4 = ["שאני", "דגים", "דיהבי", "סייארא"]) ∧
    (supportsHuna true p = false ∧ supportsHuna false true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MillInTheAlleyAndFishTraps
