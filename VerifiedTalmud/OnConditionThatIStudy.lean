import VerifiedTalmud.Catalog
/-! 49a:13. The flags mark Ḥizkiyya’s view, knowledge of halakhot, and knowledge of Torah. On Ḥizkiyya’s view halakhot are required. On Rabbi Yoḥanan’s view the written Torah is required. -/
namespace Talmud.OnConditionThatIStudy
open Catalog

def words : List String := ["על", "מנת", "שאני", "שונה", "חזקיה", "אמר", "הלכות", "ור'", "יוחנן", "אמר", "תורה"]

abbrev qualifies (hizkiyahView knowsHalakhot knowsTorah : Bool) : Bool := if hizkiyahView then knowsHalakhot else knowsTorah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((words.drop 4).take 1 = ["חזקיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["ור'", "יוחנן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 3 = ["חזקיה", "אמר", "הלכות"]) ∧
    (qualifies true true t = true ∧ qualifies true false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 4 = ["ור'", "יוחנן", "אמר", "תורה"]) ∧
    (qualifies false h true = true ∧ qualifies false h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.OnConditionThatIStudy
