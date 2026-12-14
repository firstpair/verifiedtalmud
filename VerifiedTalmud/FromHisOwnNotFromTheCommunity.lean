import VerifiedTalmud.Catalog
/-! 98a:7–8. The flags record that absorption is learned from the meal offering and that it is learned from the sin offering. Each case has its own reason (the meal offering is soft, the sin offering is hot), so neither alone would teach the other. The first flag says the animal is the owner’s own, the second that it is bought with tithe money. “Which is his” excludes the community’s and tithe money. -/
namespace Talmud.FromHisOwnNotFromTheCommunity
open Catalog

def paragraph7 : List String := ["ואיצטריך", "למכתב", "מנחה", "ואיצטריך", "למכתב", "חטאת", "דאי", "אשמעינן", "מנחה", "דאיידי", "דרכיכא", "מיבלעא", "אבל", "חטאת", "אימא", "לא", "ואי", "אשמעינן", "חטאת", "משום", "דקריר", "אבל", "מנחה", "אימא", "לא", "צריכא"]
def paragraph8 : List String := ["חטאת", "מה", "חטאת", "אינה", "באה", "אלא", "מן", "החולין", "וביום", "ובידו", "הימנית", "אף", "כל", "אינה", "באה", "אלא", "מן", "החולין", "וביום", "ובידו", "הימנית", "וחטאת", "מנלן", "אמר", "רב", "חסדא", "אמר", "קרא", "(ויקרא", "טז,", "ו)", "והקריב", "אהרן", "את", "פר", "החטאת", "אשר", "לו", "משלו", "ולא", "משל", "ציבור", "ולא", "משל", "מעשר"]

def words : List String := paragraph7 ++ paragraph8
abbrev bothNeeded (fromMeal fromSin : Bool) := fromMeal && fromSin
abbrev validSource (own tithe : Bool) := own && !tithe

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 49).take 4 = ["אמר", "רב", "חסדא", "אמר"]) else
  if p = «aaron» then decide ((words.drop 57).take 2 = ["והקריב", "אהרן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 0).take 6 = ["ואיצטריך", "למכתב", "מנחה", "ואיצטריך", "למכתב", "חטאת"]) ∧
    (bothNeeded a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 64).take 7 = ["משלו", "ולא", "משל", "ציבור", "ולא", "משל", "מעשר"]) ∧
    (validSource true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FromHisOwnNotFromTheCommunity
