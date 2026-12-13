import VerifiedTalmud.Catalog
/-! 17a:9–10. Model the reply as limiting the proposed restriction to animals eligible for sacrifice. Changing whether there is a restriction has no effect on the verdict exactly for an ineligible animal. Two observations on the same side of the eligibility distinction remain insufficient to recover which rule was applied, even if both are known. -/
namespace Talmud.YishmaelAndTheWildAnimalComparison
open Catalog

def paragraph9 : List String := ["בשלמא", "לר'", "עקיבא", "דאמר", "בשר", "תאוה", "לא", "איתסר", "כלל", "היינו", "דכתיב", "(דברים", "יב,", "כב)", "אך", "כאשר", "יאכל", "את", "הצבי", "ואת", "האיל", "כן", "תאכלנו", "אלא", "לרבי", "ישמעאל", "צבי", "ואיל", "גופיה", "מי", "הוי", "שרי"]
def paragraph10 : List String := ["כי", "אסר", "רחמנא", "בהמה", "דחזיא", "להקרבה", "אבל", "חיה", "דלא", "חזיא", "להקרבה", "לא", "אסר", "רחמנא"]

def words : List String := paragraph9 ++ paragraph10
def excluded (ban eligible : Bool) := ban && eligible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 24).take 2 = ["לרבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["עקיבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 5 = ["בשר", "תאוה", "לא", "איתסר", "כלל"] ∧
     (words.drop 26).take 6 = ["צבי", "ואיל", "גופיה", "מי", "הוי", "שרי"] ∧
     (words.drop 39).take 7 = ["חיה", "דלא", "חזיא", "להקרבה", "לא", "אסר", "רחמנא"]) ∧
    (excluded true e = excluded false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 32).take 6 = ["כי", "אסר", "רחמנא", "בהמה", "דחזיא", "להקרבה"] ∧
     (words.drop 38).take 8 = ["אבל", "חיה", "דלא", "חזיא", "להקרבה", "לא", "אסר", "רחמנא"]) ∧
    (¬ ∃ f : Bool → Bool → Bool, ∀ b, f (excluded b false) (excluded b false) = b) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.YishmaelAndTheWildAnimalComparison
