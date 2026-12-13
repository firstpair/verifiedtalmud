import VerifiedTalmud.Catalog
/-! 20b:5. If a visiting scholar with lesser standing could examine only where the senior scholar would, Rabbi Elazar’s abstention entails Ulla’s abstention. Ulla’s abstention alone would be consistent with either decision by the senior visitor under this one-way inference. -/
namespace Talmud.UllaDefersInPumbedita
open Catalog

def words : List String := ["עולא", "אקלע", "לפומבדיתא", "אייתו", "לקמיה", "דמא", "ולא", "חזא", "אמר", "ומה", "רבי", "אלעזר", "דמרא", "דארעא", "דישראל", "הוה", "כי", "מקלע", "לאתרא", "דר'", "יהודה", "לא", "חזי", "דמא", "אנא", "אחזי"]

def analogy (lesser greater : Bool) := lesser = true → greater = true

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 1 = ["עולא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 10).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 9).take 7 = ["ומה", "רבי", "אלעזר", "דמרא", "דארעא", "דישראל", "הוה"] ∧
     (words.drop 21).take 5 = ["לא", "חזי", "דמא", "אנא", "אחזי"]) ∧
    (analogy u false ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> simp [analogy]

theorem consequence (e : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 8 = ["עולא", "אקלע", "לפומבדיתא", "אייתו", "לקמיה", "דמא", "ולא", "חזא"] ∧
     (words.drop 21).take 5 = ["לא", "חזי", "דמא", "אנא", "אחזי"]) ∧
    (analogy false e ∧ analogy false (!e)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> simp [analogy]

end Talmud.UllaDefersInPumbedita
