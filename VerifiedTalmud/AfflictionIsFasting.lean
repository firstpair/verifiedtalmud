import VerifiedTalmud.Catalog
/-! 74b:5–8. With piggul and notar, punished by karet; each further step adds a lighter category from “afflict” written twice: untithed produce, carcasses, ordinary food, teruma, consecrated food. Consecrated food, which is subject to “you shall not leave over”: so every food is included in the affliction of the day. -/
namespace Talmud.AfflictionIsFasting
open Catalog

def paragraph5 : List String := ["אביא", "פגול", "ונותר", "שהן", "בכרת", "ולא", "אביא", "את", "הטבל", "שאינו", "בכרת", "ת\"ל", "תענו", "ועניתם", "את", "נפשותיכם", "ריבה"]
def paragraph6 : List String := ["אביא", "הטבל", "שהוא", "במיתה", "ולא", "אביא", "את", "הנבילה", "שאינה", "במיתה", "ת\"ל", "תענו", "ועניתם", "את", "נפשותיכם", "ריבה"]
def paragraph7 : List String := ["אביא", "את", "הנבילה", "שהוא", "בלאו", "ולא", "אביא", "את", "החולין", "שאינן", "בלאו", "ת\"ל", "תענו", "ועניתם", "את", "נפשותיכם", "ריבה"]
def paragraph8 : List String := ["אביא", "החולין", "שאינן", "בקום", "אכול", "ולא", "אביא", "את", "התרומה", "שהיא", "בקום", "אכול", "ת\"ל", "תענו", "ועניתם", "את", "נפשותיכם", "ריבה", "אביא", "את", "התרומה", "שאינה", "בבל", "תותירו", "ולא", "אביא", "את", "הקדשים", "שהן", "בבל", "תותירו", "תלמוד", "לומר", "תענו", "ועניתם", "את", "נפשותיכם", "ריבה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev chain : List String := ["פגול", "טבל", "נבילה", "חולין", "תרומה", "קדשים"]
abbrev forbiddenFood (food : String) : Bool := chain.contains food

theorem textualCase  :
    ((words.drop 0).take 5 = ["אביא", "פגול", "ונותר", "שהן", "בכרת"]) ∧
    (chain.length = 6 ∧ forbiddenFood "פגול" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 68).take 6 = ["אביא", "את", "התרומה", "שאינה", "בבל", "תותירו"]) ∧
    (chain.getLast? = some "קדשים" ∧ forbiddenFood "קדשים" = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AfflictionIsFasting
