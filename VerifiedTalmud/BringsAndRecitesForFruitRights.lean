import VerifiedTalmud.Catalog
/-! 96a:18–19. The flags mark that rights to the fruit count as ownership of the land and that he holds only fruit rights. Reish Lakish: he brings first fruits without reciting. Same flags. Rabbi Yoḥanan: rights to fruit are like owning the land itself, so he brings and recites. -/
namespace Talmud.BringsAndRecitesForFruitRights
open Catalog

def paragraph18 : List String := ["בעל", "פלוגתא", "דר'", "יוחנן", "ור\"ל", "דאיתמר", "המוכר", "שדהו", "לחבירו", "לפירות", "ר'", "יוחנן", "אומר", "מביא", "וקורא", "ריש", "לקיש", "אומר", "מביא", "ואינו", "קורא"]
def paragraph19 : List String := ["ר'", "יוחנן", "אומר", "מביא", "וקורא", "קנין", "פירות", "כקנין", "הגוף", "דמי", "וריש", "לקיש", "אומר", "מביא", "ואינו", "קורא", "קנין", "פירות", "לאו", "כקנין", "הגוף", "דמי"]

def words : List String := paragraph18 ++ paragraph19
abbrev recites (fruitAsBody fruitsOnly : Bool) : Bool := fruitAsBody || !fruitsOnly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 6 = ["ריש", "לקיש", "אומר", "מביא", "ואינו", "קורא"]) ∧
    (recites false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 5 = ["קנין", "פירות", "כקנין", "הגוף", "דמי"]) ∧
    (recites true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BringsAndRecitesForFruitRights
