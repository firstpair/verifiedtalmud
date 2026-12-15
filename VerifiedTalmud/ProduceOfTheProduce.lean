import VerifiedTalmud.Catalog
/-! 83b:6. Generation 1 is produce, 2 produce of the produce. Land she brought in that yielded crops gives produce. If he sold the produce, bought land with it and that land yielded crops, those are produce of the produce, which Rabbi Yehuda says he always eats. -/
namespace Talmud.ProduceOfTheProduce
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "לעולם", "הוא", "אוכל", "פירי", "פירות:", "תנו", "רבנן", "אלו", "הן", "פירות", "ואלו", "הן", "פירי", "פירות", "הכניסה", "לו", "קרקע", "ועשתה", "פירות", "הרי", "הן", "פירות", "מכר", "פירות", "ולקח", "מהן", "קרקע", "ועשתה", "פירות", "הרי", "הן", "פירי", "פירות"]

abbrev generation (landFromProduce produced : Bool) : Nat := if produced then (if landFromProduce then 2 else 1) else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 8 = ["הכניסה", "לו", "קרקע", "ועשתה", "פירות", "הרי", "הן", "פירות"]) ∧
    (generation false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 11 = ["מכר", "פירות", "ולקח", "מהן", "קרקע", "ועשתה", "פירות", "הרי", "הן", "פירי", "פירות"]) ∧
    (generation true true = 2 ∧ generation true false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProduceOfTheProduce
