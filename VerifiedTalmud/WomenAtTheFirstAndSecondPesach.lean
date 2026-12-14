import VerifiedTalmud.Catalog
/-! 91b:11. Status: 0 excluded, 1 optional, 2 obligatory. Views: 0 Rabbi Yehuda, 1 Rabbi Yosei, 2 Rabbi Shimon (from the preceding lines). As corrected, a woman is obligated at the first Pesaḥ and optional at the second. Only Rabbi Yehuda’s view gives obligation at the first and option at the second: Rabbi Yosei obligates her at the second as well, and Rabbi Shimon makes the first optional. -/
namespace Talmud.WomenAtTheFirstAndSecondPesach
open Catalog

def words : List String := ["כמאן", "אזלא", "הא", "דאמר", "רבי", "אלעזר", "אשה", "בראשון", "חובה", "ובשני", "רשות", "ודוחה", "את", "השבת", "אי", "רשות", "אמאי", "דוחה", "את", "השבת", "אלא", "אימא", "בשני", "רשות", "ובראשון", "חובה", "ודוחה", "את", "השבת", "כמאן", "כרבי", "יהודה"]

abbrev womanStatus (view : Nat) (first : Bool) : Nat := if view = 0 then (if first then 2 else 1) else if view = 1 then 2 else (if first then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 4 = ["דאמר", "רבי", "אלעזר", "אשה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 8 = ["אשה", "בראשון", "חובה", "ובשני", "רשות", "ודוחה", "את", "השבת"]) ∧
    (womanStatus 0 true = 2 ∧ womanStatus 0 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 3 = ["כמאן", "כרבי", "יהודה"]) ∧
    (womanStatus 1 false ≠ 1 ∧ womanStatus 2 true ≠ 2 ∧ womanStatus 0 true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomenAtTheFirstAndSecondPesach
