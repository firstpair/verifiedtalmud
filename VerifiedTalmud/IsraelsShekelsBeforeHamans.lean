import VerifiedTalmud.Catalog
/-! 13b:20–21. The first flag says Israel’s shekels are announced on the first of Adar, the second that Haman weighs his silver later. It was known that Haman would weigh shekels against Israel. On the first of Adar the shekels are announced, so Israel’s shekels came before Haman’s. -/
namespace Talmud.IsraelsShekelsBeforeHamans
open Catalog

def paragraph20 : List String := ["אם", "על", "המלך", "טוב", "יכתב", "לאבדם", "ועשרת", "אלפים", "ככר", "כסף", "וגו'", "אמר", "ריש", "לקיש", "גלוי", "וידוע", "לפני", "מי", "שאמר", "והיה", "העולם", "שעתיד", "המן", "לשקול", "שקלים", "על", "ישראל", "לפיכך", "הקדים", "שקליהן", "לשקליו"]
def paragraph21 : List String := ["והיינו", "דתנן", "באחד", "באדר", "משמיעין", "על", "השקלים", "ועל", "הכלאים"]

def words : List String := paragraph20 ++ paragraph21
abbrev precedes (announcedFirstOfAdar hamanLater : Bool) : Bool := announcedFirstOfAdar && hamanLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 2 = ["ריש", "לקיש"]) else
  if p = «haman» then decide ((words.drop 22).take 1 = ["המן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «haman» = true ∧
     (words.drop 21).take 6 = ["שעתיד", "המן", "לשקול", "שקלים", "על", "ישראל"]) ∧
    (precedes a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «haman» = true ∧
     (words.drop 33).take 7 = ["באחד", "באדר", "משמיעין", "על", "השקלים", "ועל", "הכלאים"]) ∧
    (precedes true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.IsraelsShekelsBeforeHamans
