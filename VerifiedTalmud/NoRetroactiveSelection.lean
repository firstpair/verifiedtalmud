import VerifiedTalmud.Catalog
/-! 36b:13. The first flag records acceptance of retroactive selection. The passage attributes its rejection to Rabbi Yehuda. The cited case of wine bought from Samaritans serves as the proof. Its details are not modeled. -/
namespace Talmud.NoRetroactiveSelection
open Catalog

def words : List String := ["לא", "סלקא", "דעתך", "דהא", "שמעינן", "ליה", "לרבי", "יהודה", "דלית", "ליה", "ברירה", "דתנן", "הלוקח", "יין", "מבין", "הכותים"]

abbrev designated (bereira laterChoice : Bool) := bereira && laterChoice

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 1 = ["יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 8 = ["דהא", "שמעינן", "ליה", "לרבי", "יהודה", "דלית", "ליה", "ברירה"]) ∧
    (designated false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 5 = ["דתנן", "הלוקח", "יין", "מבין", "הכותים"]) ∧
    (designated b c = true ↔ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.NoRetroactiveSelection
