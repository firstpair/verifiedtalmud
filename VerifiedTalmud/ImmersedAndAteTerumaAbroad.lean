import VerifiedTalmud.Catalog
/-! 27b:1–2. The first flag marks impurity from a corpse, the second immersion. Rav: for teruma grown outside the Land of Israel, one impure from a corpse may immerse and eat, even without sprinkling. Mar Zutra in the name of Rav Sheshet let one impure from a creeping animal immerse and eat at once, but the halakha does not follow these rulings; the ordinary rule stands, which requires both immersion and sunset. The flags mark these. -/
namespace Talmud.ImmersedAndAteTerumaAbroad
open Catalog

def paragraph1 : List String := ["וכי", "הזאה", "יש", "לנו", "אמר", "ליה", "רמי", "בר", "חמא", "לא", "ליחוש", "ליה", "לסבא", "אדהכי", "אתא", "רב", "עמרם", "אמר", "להו", "הכי", "אמר", "רב", "טמא", "מת", "טובל", "ואוכל", "בתרומת", "חוצה", "לארץ"]
def paragraph2 : List String := ["ולית", "הלכתא", "כוותיה", "דאמר", "מר", "זוטרא", "משמיה", "דרב", "ששת", "טמא", "שרץ", "טובל", "ואוכל", "בתרומת", "חוצה", "לארץ", "ולית", "הלכתא", "כוותיה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayEatAbroad (corpse immersed : Bool) := !corpse || immersed
abbrev mayEatNow (immersed sunset : Bool) := immersed && sunset

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 4).take 5 = ["אמר", "ליה", "רמי", "בר", "חמא"]) else
  if p = «rav-amram» then decide ((words.drop 14).take 3 = ["אתא", "רב", "עמרם"]) else
  if p = «rav» then decide ((words.drop 19).take 3 = ["הכי", "אמר", "רב"]) else
  if p = «mar-zutra» then decide ((words.drop 32).take 3 = ["דאמר", "מר", "זוטרא"]) else
  if p = «rav-sheshet» then decide ((words.drop 35).take 3 = ["משמיה", "דרב", "ששת"]) else
  false

theorem textualCase (c i : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 22).take 7 = ["טמא", "מת", "טובל", "ואוכל", "בתרומת", "חוצה", "לארץ"]) ∧
    (mayEatAbroad c i = false ↔ c = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

theorem consequence (i s : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 38).take 7 = ["טמא", "שרץ", "טובל", "ואוכל", "בתרומת", "חוצה", "לארץ"]) ∧
    (mayEatNow i s = true ↔ i = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

end Talmud.ImmersedAndAteTerumaAbroad
