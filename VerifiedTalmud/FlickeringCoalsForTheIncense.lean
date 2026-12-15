import VerifiedTalmud.Catalog
/-! 75b:6–8. The flags mark flickering coals and smoldering ones. Abaye’s reading ends: he brings from the flickering coals, not the dying ones. The flags mark a pan of half coals and half flame, and that it would be all coal by the time it is brought inside. Rava says the verse excludes this mixture even so. Rabbah’s objection stands between the two readings. -/
namespace Talmud.FlickeringCoalsForTheIncense
open Catalog

def paragraph6 : List String := ["אמר", "אביי", "תריץ", "הכי", "גחלי", "יכול", "עוממות", "ולא", "לוחשות", "ת\"ל", "אש", "אי", "אש", "יכול", "רצה", "שלהבת", "יביא", "רצה", "גחלת", "יביא", "ת\"ל", "גחלי", "הא", "כיצד", "מביא", "מן", "הלוחשות"]
def paragraph7 : List String := ["אמר", "רבה", "רצה", "גחלת", "יביא", "רצה", "שלהבת", "יביא", "שלהבת", "בלא", "גחלת", "היכי", "משכחת", "לה", "כגון", "דשפייה", "למנא", "משחא", "ואתלי", "ביה", "נורא", "ההוא", "למה", "לי", "קרא", "למעוטי", "השתא", "לפני", "מלך", "בשר", "ודם", "אין", "עושין", "כן", "לפני", "מלך", "מלכי", "המלכים", "הקב\"ה", "לא", "כל", "שכן"]
def paragraph8 : List String := ["אלא", "אמר", "רבא", "תריץ", "הכי", "גחלי", "יכול", "עוממות", "ולא", "לוחשות", "ת\"ל", "אש", "אי", "אש", "יכול", "יביא", "מחצה", "גחלת", "ומחצה", "שלהבת", "אדעייל", "לגואי", "הוי", "כוליה", "גחלת", "תלמוד", "לומר", "(ויקרא", "טז,", "יב)", "ולקח", "מלא", "המחתה", "גחלי", "אש", "מעל", "המזבח", "משעת", "לקיחה", "ניהוי", "גחלים"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev bringsFrom (flickering smoldering : Bool) : Bool := flickering && !smoldering
abbrev excludedMixture (halfFlame becomesCoalInside : Bool) : Bool := halfFlame && becomesCoalInside

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 28).take 1 = ["רבה"]) else
  if p = «rava» then decide ((words.drop 71).take 1 = ["רבא"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 5 = ["הא", "כיצד", "מביא", "מן", "הלוחשות"]) ∧
    (bringsFrom f s = true ↔ f = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (h c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 84).take 5 = ["יביא", "מחצה", "גחלת", "ומחצה", "שלהבת"]) ∧
    (excludedMixture h c = true ↔ h = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

end Talmud.FlickeringCoalsForTheIncense
