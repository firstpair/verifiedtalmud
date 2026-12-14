import VerifiedTalmud.Catalog
/-! 65a:8–10. Flags: Rabbi Akiva’s view, a significant action, a minor action. Reish Lakish: Rabbi Akiva dispenses with a significant action but still needs a minor one, so the sorcerer, with none, brings nothing. The twisting of the lips counts as a minor action, which suffices for Rabbi Akiva. -/
namespace Talmud.MinorActForSinOfferingOfSorcerer
open Catalog

def paragraph8 : List String := ["ורבי", "יוחנן", "מ\"ט", "לא", "אמר", "כריש", "לקיש", "אמר", "לך", "מתני'", "דכריתות", "ר'", "עקיבא", "היא", "דאמר", "לא", "בעינן", "מעשה"]
def paragraph9 : List String := ["וריש", "לקיש", "נהי", "דלא", "בעי", "ר'", "עקיבא", "מעשה", "רבה", "מעשה", "זוטא", "בעי"]
def paragraph10 : List String := ["מגדף", "מאי", "מעשה", "איכא", "עקימת", "שפתיו", "הוי", "מעשה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev sinOffering (akivaView majorAct minorAct : Bool) := majorAct || (akivaView && minorAct)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ורבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 18).take 2 = ["וריש", "לקיש"]) else
  if p = «rabbi-akiva» then decide ((words.drop 12).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 26).take 4 = ["רבה", "מעשה", "זוטא", "בעי"]) ∧
    (sinOffering a false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 34).take 4 = ["עקימת", "שפתיו", "הוי", "מעשה"]) ∧
    (sinOffering true m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MinorActForSinOfferingOfSorcerer
