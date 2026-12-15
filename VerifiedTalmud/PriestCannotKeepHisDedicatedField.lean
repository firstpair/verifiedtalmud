import VerifiedTalmud.Catalog
/-! 34a:6–8. The first flag marks the priest’s own hallowed things, the second the Levites’ eternal possession. One might think it is like his hallowed things; the verse teaches it does not stay his. His ancestral field is an eternal possession, but not his dedicated field. The first flag marks a field the priest consecrated, the second the Jubilee: it goes to the priesthood. -/
namespace Talmud.PriestCannotKeepHisDedicatedField
open Catalog

def paragraph6 : List String := ["אמר", "רמי", "בר", "חמא", "איצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "וכתיב", "(במדבר", "ה,", "י)", "ואיש", "את", "קדשיו", "לו", "יהיו", "הא", "נמי", "כי", "קדשיו", "דמיא"]
def paragraph7 : List String := ["מי", "דמי", "קדשיו", "לאו", "ברשותו", "הכא", "ברשותו"]
def paragraph8 : List String := ["אלא", "אמר", "רב", "נחמן", "איצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "וכתיב", "(ויקרא", "כה,", "לד)", "כי", "אחוזת", "עולם", "הוא", "להם", "הא", "נמי", "אחוזתו", "היא", "קא", "משמע", "לן", "אחוזתו", "אחוזתו", "אין", "חרמו", "לא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev staysHis (ownHallowed ancestralLevite : Bool) : Bool := false
abbrev goesToPriests (consecratedByPriest jubilee : Bool) : Bool := consecratedByPriest && jubilee

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 31).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 13).take 5 = ["ואיש", "את", "קדשיו", "לו", "יהיו"]) ∧
    (staysHis true l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (j : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 55).take 5 = ["אחוזתו", "אחוזתו", "אין", "חרמו", "לא"]) ∧
    (goesToPriests true j = j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.PriestCannotKeepHisDedicatedField
