import VerifiedTalmud.Catalog
/-! 114b:8. A baraita was taught in accordance with Rabbi Yoḥanan. The first flag marks agreement, the second that it is his view. Yom Kippur that falls on Shabbat, modeled with the seventh weekday as Shabbat. -/
namespace Talmud.BaraitaForRabbiYochananOnYomKippur
open Catalog

def words : List String := ["תניא", "כוותיה", "דרבי", "יוחנן", "יוה\"כ", "שחל", "להיות", "בשבת"]

abbrev supports (baraitaAgrees named : Bool) : Bool := baraitaAgrees && named
abbrev onShabbat (weekday : Nat) : Bool := weekday % 7 == 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 2 = ["תניא", "כוותיה"]) ∧
    (supports true true = true ∧ supports false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 3 = ["שחל", "להיות", "בשבת"]) ∧
    (onShabbat 7 = true ∧ onShabbat 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BaraitaForRabbiYochananOnYomKippur
