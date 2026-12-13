import VerifiedTalmud.Catalog
/-! 2b:20. Count the highlighted case once. Bivi’s objection groups every remaining case in one lapse into at most one further obligation. The two counts differ only with at least two further cases. A total exceeding two rules out the grouped count. For the separate count the total then determines how many further cases there were. -/
namespace Talmud.BiviAndTheSingleLapse
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "ביבי", "בר", "אביי", "אימא", "אחותו", "דפרט", "קרא", "ניחייב", "חדא", "עלה", "וכולן", "כיון", "דבהעלם", "אחת", "לא", "ניחייב", "אלא", "אחת"]

def bundled (others : Nat) := 1 + min 1 others
def separate (others : Nat) := 1 + others

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 2).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 7).take 3 = ["אחותו", "דפרט", "קרא"] ∧
     (words.drop 10).take 3 = ["ניחייב", "חדא", "עלה"] ∧
     (words.drop 13).take 4 = ["וכולן", "כיון", "דבהעלם", "אחת"]) ∧
    (bundled n ≠ separate n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold bundled separate
  omega

theorem consequence (t n : Nat) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 15).take 2 = ["דבהעלם", "אחת"] ∧
     (words.drop 17).take 4 = ["לא", "ניחייב", "אלא", "אחת"]) ∧
    (2 < t → (bundled n = t ∨ separate n = t ↔ n = t-1)) := by
  refine ⟨by decide, ?_⟩
  unfold bundled separate
  omega

end Talmud.BiviAndTheSingleLapse
