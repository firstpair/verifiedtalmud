import VerifiedTalmud.Catalog
/-! 87a:13. Number the days. Rabbi Yoḥanan groups the tenth with the day before and Reish Lakish with the day after. The laws of the eleventh day are the topic to which the term is applied. -/
namespace Talmud.TenthLikeNinthOrEleventh
open Catalog

def words : List String := ["דבר", "זה", "הלכה", "זו", "הלכות", "אחד", "עשר", "דאיתמר", "עשירי", "ר'", "יוחנן", "אמר", "עשירי", "כתשיעי", "ור\"ש", "בן", "לקיש", "אמר", "עשירי", "כאחד", "עשר"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 1 = ["לקיש"]) else
  false

theorem textualCase (x : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 2 = ["עשירי", "כתשיעי"] ∧
     (words.drop 18).take 3 = ["עשירי", "כאחד", "עשר"]) ∧
    (x = 10 → x - 1 = 9 ∧ x + 1 = 11) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 3 = ["הלכות", "אחד", "עשר"]) ∧
    (n = 11 → n - 10 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenthLikeNinthOrEleventh
