import VerifiedTalmud.Catalog
/-! 83a:14. An impure priest ate pure teruma. The predicate identifies the cited case only. The priest is impure and the teruma pure. Other combinations fall outside this example and receive no ruling here. -/
namespace Talmud.ShmuelOnPureTerumaAndAnImpurePriest
open Catalog

def words : List String := ["וכהן", "טמא", "שאכל", "תרומה", "טהורה", "מנלן", "דאמר", "שמואל", "מניין", "לכהן", "טמא", "שאכל", "תרומה", "טהורה", "שהוא", "במיתה", "בידי", "שמים", "דכתיב", "(ויקרא", "כב,", "ט)", "ושמרו", "את", "משמרתי", "ולא", "ישאו", "עליו", "חטא", "וגו'"]

abbrev citedCase (impurePriest pureTeruma ate : Bool) := impurePriest && pureTeruma && ate

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 10 = ["מניין", "לכהן", "טמא", "שאכל", "תרומה", "טהורה", "שהוא", "במיתה", "בידי", "שמים"]) ∧
    (citedCase true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 7 = ["ושמרו", "את", "משמרתי", "ולא", "ישאו", "עליו", "חטא"]) ∧
    (citedCase i p true = true ↔ i = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.ShmuelOnPureTerumaAndAnImpurePriest
