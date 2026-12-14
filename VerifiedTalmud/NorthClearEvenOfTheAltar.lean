import VerifiedTalmud.Catalog
/-! 59a:8–9. The flags mark vessels in the north, the altar in the north, and the stricter reading. On Rabbi Yosei HaGelili’s view “northward” requires only that the north be clear of vessels, so the altar may stand there. Rabbi Eliezer ben Ya’akov requires the north to be clear of everything, even the altar. The catalog has two Tannaim of this name and the passage does not settle which, so he is left unnamed. -/
namespace Talmud.NorthClearEvenOfTheAltar
open Catalog

def paragraph8 : List String := ["אמר", "קרא", "צפונה", "שיהא", "צפון", "פנוי", "מכלים"]
def paragraph9 : List String := ["מאן", "תנא", "דפליג", "עליה", "דר'", "יוסי", "הגלילי", "ר\"א", "בן", "יעקב", "היא", "דתניא", "ר\"א", "בן", "יעקב", "אומר", "צפונה", "שיהא", "צפון", "פנוי", "מכלום", "ואפילו", "מן", "המזבח"]

def words : List String := paragraph8 ++ paragraph9
abbrev northClear (vessels altar strict : Bool) := !vessels && (!strict || !altar)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 11).take 3 = ["דר'", "יוסי", "הגלילי"]) else
  false

theorem textualCase (v a : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 2).take 5 = ["צפונה", "שיהא", "צפון", "פנוי", "מכלים"]) ∧
    (northClear v a false = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases a <;> decide

theorem consequence (v a : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 28).take 3 = ["ואפילו", "מן", "המזבח"]) ∧
    (northClear v a true = true ↔ v = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases a <;> decide

end Talmud.NorthClearEvenOfTheAltar
