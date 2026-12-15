import VerifiedTalmud.Catalog
/-! 64b:19. Within the reported twelve months partition Rabbi Yehuda HaNasi’s four nights into those during minority and all others. Characterize the proposed distribution without deciding whether the Gemara accepts it. -/
namespace Talmud.FourNightsWithinTwelveMonths
open Catalog

def words : List String := ["מיתיבי", "מעשה", "ונתן", "לה", "רבי", "ארבע", "לילות", "מתוך", "י\"ב", "חדש", "ה\"ד", "אילימא", "דיהיב", "לה", "כולהו", "בימי", "קטנות"]

abbrev allocation (early later : Nat) := early + later = 4

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 3 = ["ונתן", "לה", "רבי"]) else
  false

theorem textualCase (e l : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 2).take 8 = ["ונתן", "לה", "רבי", "ארבע", "לילות", "מתוך", "י\"ב", "חדש"]) ∧
    (allocation e l → l = 4 - e) := by
  refine ⟨by decide, ?_⟩
  unfold allocation; omega

theorem consequence (e l : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 11).take 6 = ["אילימא", "דיהיב", "לה", "כולהו", "בימי", "קטנות"]) ∧
    (allocation e l → (e = 4 ↔ l = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold allocation; omega

end Talmud.FourNightsWithinTwelveMonths
