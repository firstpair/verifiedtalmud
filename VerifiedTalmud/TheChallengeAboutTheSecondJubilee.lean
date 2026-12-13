import VerifiedTalmud.Catalog
/-! 26b:4. Among the three teachers named in this challenge, excluding transfer to the priests leaves only Rabbi Eliezer on the premises of the question. The following discussion revisits those premises. Both Rabbi Yehuda and Rabbi Shimon agree on the transfer assumed here. Thus a positive transfer observation cannot identify a unique teacher. -/
namespace Talmud.TheChallengeAboutTheSecondJubilee
open Catalog

def words : List String := ["ולמאן", "אי", "לרבי", "יהודה", "ורבי", "שמעון", "לכהנים", "נפקא", "אלא", "לאו", "לרבי", "אליעזר", "ושמע", "מינה", "בעלים", "ביובל", "שני", "כאחר", "דמו"]

def fits (p : Person) (goesToPriests : Bool) := (p = «rabbi-eliezer-b-hyrcanus» ∨ p = «rabbi-yehudah-b-ilai» ∨ p = «shimon-bar-yochai») ∧ (goesToPriests = true ↔ p = «rabbi-yehudah-b-ilai» ∨ p = «shimon-bar-yochai»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["לרבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 2 = ["ורבי", "שמעון"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 2 = ["לרבי", "אליעזר"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 7 = ["אי", "לרבי", "יהודה", "ורבי", "שמעון", "לכהנים", "נפקא"] ∧
     (words.drop 8).take 4 = ["אלא", "לאו", "לרבי", "אליעזר"]) ∧
    (fits p false ↔ p = «rabbi-eliezer-b-hyrcanus») := by
  refine ⟨by decide, ?_⟩
  by_cases h : p = «rabbi-eliezer-b-hyrcanus»
  · subst p
    simp [fits]
    decide
  · simp [fits,h]
    grind

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 6 = ["לרבי", "יהודה", "ורבי", "שמעון", "לכהנים", "נפקא"]) ∧
    (fits «rabbi-yehudah-b-ilai» true ∧ fits «shimon-bar-yochai» true ∧ ¬ (∀ p q, fits p true → fits q true → p = q)) := by
  refine ⟨by decide, ?_⟩
  have h : fits «rabbi-yehudah-b-ilai» true := by simp [fits]
  have s : fits «shimon-bar-yochai» true := by simp [fits]
  exact ⟨h,s,fun u => (by decide : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai») (u _ _ h s)⟩

end Talmud.TheChallengeAboutTheSecondJubilee
