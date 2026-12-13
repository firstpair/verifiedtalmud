import VerifiedTalmud.Catalog
/-! 82a:6. Index the three groups by first appearance, beginning at zero. In Rabbi Akiva’s cumulative reading each new stage adds exactly the next group. The last reading includes all three groups, and the only member it adds over the previous stage is the lesser sacred offerings. -/
namespace Talmud.AkivaAndTheTwoExtensions
open Catalog

def words : List String := ["אלא", "טעמא", "דרבי", "עקיבא", "מחטאת", "וכל", "חטאת", "דתניא", "חטאת", "אין", "לי", "אלא", "חטאת;", "קדשי", "קדשים", "מנין", "ת\"ל", "(ויקרא", "ו,", "כג)", "כל", "חטאת", "קדשים", "קלים", "מנין", "ת\"ל", "וכל", "חטאת", "דברי", "רבי", "עקיבא"]

def reaches (stage offering : Nat) := offering ≤ stage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 2 = ["דרבי", "עקיבא"]) else
  false

theorem textualCase (s g : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 14 = ["חטאת", "אין", "לי", "אלא", "חטאת;", "קדשי", "קדשים", "מנין", "ת\"ל", "(ויקרא", "ו,", "כג)", "כל", "חטאת"]) ∧
    ((reaches (s+1) g ∧ ¬ reaches s g) ↔ g = s+1) := by
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

theorem consequence (g : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 9 = ["קדשים", "קלים", "מנין", "ת\"ל", "וכל", "חטאת", "דברי", "רבי", "עקיבא"]) ∧
    (g ≤ 2 → reaches 2 g ∧ (¬ reaches 1 g ↔ g = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

end Talmud.AkivaAndTheTwoExtensions
