import VerifiedTalmud.Catalog
/-! 69b:2–3. Ulla reports in the name of Rabbi Shimon ben Yehotzadak that the Sages declared the excreted flesh pure, since it was digested. The first flag marks flesh, the second hard matter. Bones are harder and are not counted as digested, so they stay impure. -/
namespace Talmud.WolvesSwallowedTwoChildren
open Catalog

def paragraph2 : List String := ["תפשוט", "ליה", "מהא", "דאמר", "עולא", "משום", "ר\"ש", "בר", "יהוצדק", "מעשה", "ובלעו", "זאבים", "שני", "תינוקות", "בעבר", "הירדן", "ובא", "מעשה", "לפני", "חכמים", "וטהרו", "את", "הבשר"]
def paragraph3 : List String := ["שאני", "בשר", "דרכיך", "ולפשוט", "מסיפא", "וטמאו", "את", "העצמות", "שאני", "עצמות", "דאקושי", "טפי"]

def words : List String := paragraph2 ++ paragraph3
abbrev pureAfterDigestion (flesh hard : Bool) : Bool := flesh && !hard
abbrev teller : Person := «ulla»
abbrev authority : Person := «rabbi-shimon-b-yehotsadak»

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 3).take 2 = ["דאמר", "עולא"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 6).take 3 = ["ר\"ש", "בר", "יהוצדק"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 20).take 3 = ["וטהרו", "את", "הבשר"]) ∧
    (teller = «ulla» ∧ authority = «rabbi-shimon-b-yehotsadak» ∧ pureAfterDigestion true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 31).take 4 = ["שאני", "עצמות", "דאקושי", "טפי"]) ∧
    (pureAfterDigestion false true = false ∧ pureAfterDigestion true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WolvesSwallowedTwoChildren
