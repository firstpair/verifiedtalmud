import VerifiedTalmud.Catalog
/-! 26a:3. The first flag marks Reish Lakish’s view, the second a vessel that can be lifted with one hand. In his view only such a vessel is “small”. In Rabbi Yoḥanan’s view (the second flag value false) the am ha’aretz is believed even about vessels that cannot be lifted with one hand, so the outcome does not depend on size. -/
namespace Talmud.SmallEarthenVesselsInModiim
open Catalog

def words : List String := ["תנא", "נאמנין", "בכלי", "חרס", "הדקין", "לקודש", "אמר", "ר\"ל", "והוא", "שניטלין", "בידו", "אחת", "ור'", "יוחנן", "אמר", "אפי'", "שאין", "ניטלין", "בידו", "אחת"]

abbrev credible (strictView oneHand : Bool) : Bool := !strictView || oneHand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 6 = ["אמר", "ר\"ל", "והוא", "שניטלין", "בידו", "אחת"]) ∧
    (credible true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 5 = ["אפי'", "שאין", "ניטלין", "בידו", "אחת"]) ∧
    (credible false h = true ∧ (credible true false = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SmallEarthenVesselsInModiim
