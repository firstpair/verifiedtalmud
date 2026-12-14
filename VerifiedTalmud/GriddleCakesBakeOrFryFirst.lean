import VerifiedTalmud.Catalog
/-! 50b:16–17. Step 1 is baking and 2 is frying. Rabbi Ḥiyya bar Abba transmits baking first in Rabbi Yoḥanan’s name; Rabbi Asi transmits frying first in the name of Rabbi Ḥanina, who is left unnamed because several sages share that name. Reading na’ah, nice, means baked first; reading na, half-done, means fried first. Each reading gives back the order its speaker transmits. -/
namespace Talmud.GriddleCakesBakeOrFryFirst
open Catalog

def paragraph16 : List String := ["איתמר", "חביתי", "כהן", "גדול", "כיצד", "עושין", "אותן", "רבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "אופה", "ואח\"כ", "מטגנה", "רבי", "אסי", "א\"ר", "חנינא", "מטגנה", "ואח\"כ", "אופה"]
def paragraph17 : List String := ["א\"ר", "חייא", "בר", "אבא", "כוותיה", "דידי", "מסתברא", "תופיני", "תאפינה", "נאה", "רבי", "אסי", "אמר", "כוותיה", "דידי", "מסתברא", "תופיני", "תאפינה", "נא"]

def words : List String := paragraph16 ++ paragraph17
abbrev firstStep (p : Person) : Nat := if p = «rabbi-chiyya-b-abba» then 1 else if p = «rabbi-assi» then 2 else 0
abbrev fromWord (naah : Bool) : Nat := if naah then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 7).take 5 = ["רבי", "חייא", "בר", "אבא", "א\"ר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 3 = ["א\"ר", "יוחנן", "אופה"]) else
  if p = «rabbi-assi» then decide ((words.drop 16).take 3 = ["רבי", "אסי", "א\"ר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 7).take 9 = ["רבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "אופה", "ואח\"כ", "מטגנה"]) ∧
    (firstStep «rabbi-chiyya-b-abba» = 1 ∧ firstStep «rabbi-assi» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 27).take 6 = ["כוותיה", "דידי", "מסתברא", "תופיני", "תאפינה", "נאה"]) ∧
    (fromWord true = firstStep «rabbi-chiyya-b-abba» ∧ fromWord false = firstStep «rabbi-assi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GriddleCakesBakeOrFryFirst
