import VerifiedTalmud.Catalog
/-! 20a:16. In Rava’s reading compare Rabbi Elazar ben Shimon with Rabbi Yoḥanan as supplied in the bracketed reading. Hold all other requirements fixed. Start distinguishes beginning from end of service. Given only these two phases, acceptance by both implies an initially valid sanctification at the beginning of service. -/
namespace Talmud.RavaServiceBoundary
open Catalog

def words : List String := ["רבא", "אמר", "לעולם", "רבי", "אלעזר", "ברבי", "שמעון", "[היא", "וראה", "ר\"י", "דבריו]", "בתחילת", "עבודה", "ולא", "בסוף", "עבודה"]

abbrev carry (who : Person) (start valid : Bool) := valid && (decide (who = «rabbi-elazar-b-shimon») || start)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 4).take 1 = ["אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["ר\"י"]) else
  false

theorem textualCase (start valid : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["רבא", "אמר", "לעולם", "רבי", "אלעזר", "ברבי", "שמעון"] ∧
     (words.drop 11).take 5 = ["בתחילת", "עבודה", "ולא", "בסוף", "עבודה"]) ∧
    (carry «rabbi-elazar-b-shimon» start valid ≠ carry «rabbi-yochanan-b-napacha» start valid ↔ valid = true ∧ start = false) := by
  refine ⟨by decide, ?_⟩
  cases start <;> cases valid <;> decide

theorem consequence (start valid : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 4 = ["[היא", "וראה", "ר\"י", "דבריו]"]) ∧
    ((carry «rabbi-elazar-b-shimon» start valid && carry «rabbi-yochanan-b-napacha» start valid) = true ↔ start = true ∧ valid = true) := by
  refine ⟨by decide, ?_⟩
  cases start <;> cases valid <;> decide

end Talmud.RavaServiceBoundary
