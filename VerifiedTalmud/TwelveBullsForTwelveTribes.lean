import VerifiedTalmud.Catalog
/-! 4b:19. The flag marks Rabbi Meir’s view; the number is the count of tribes, twelve. Rabbi Meir requires one bull of the community; Rabbi Yehuda, a bull for each of the twelve tribes. By Rabbi Meir a bull and a goat, two animals; by Rabbi Yehuda twelve bulls and twelve goats, twenty-four. -/
namespace Talmud.TwelveBullsForTwelveTribes
open Catalog

def words : List String := ["מתני׳", "הורו", "ב\"ד", "ועשו", "כל", "הקהל", "או", "רובן", "על", "פיהן", "מביאין", "פר", "ובעבודת", "כוכבים", "מביאין", "פר", "ושעיר", "דברי", "ר\"מ", "ר'", "יהודה", "אומר", "י\"ב", "שבטים", "מביאין", "י\"ב", "פרים", "ובעבודת", "כוכבים", "מביאין", "י\"ב", "פרים", "ושנים", "עשר", "שעירים"]

abbrev bulls (meirView : Bool) (tribes : Nat) : Nat := if meirView then 1 else tribes
abbrev idolOfferings (meirView : Bool) (tribes : Nat) : Nat := if meirView then 2 else 2 * tribes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 17).take 2 = ["דברי", "ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 8 = ["ר'", "יהודה", "אומר", "י\"ב", "שבטים", "מביאין", "י\"ב", "פרים"]) ∧
    (bulls true 12 = 1 ∧ bulls false 12 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 8 = ["ובעבודת", "כוכבים", "מביאין", "י\"ב", "פרים", "ושנים", "עשר", "שעירים"]) ∧
    (idolOfferings true 12 = 2 ∧ idolOfferings false 12 = 24) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwelveBullsForTwelveTribes
