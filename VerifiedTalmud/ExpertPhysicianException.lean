import VerifiedTalmud.Catalog
/-! 28a:12. The flags record that the patient is an expert physician and that heretics would risk their own lives to harm him. Both are called expert physicians. Only the second flag differs between them in the answer. -/
namespace Talmud.ExpertPhysicianException
open Catalog

def words : List String := ["דרבי", "יוחנן", "רופא", "מומחה", "הוה", "דרבי", "אבהו", "נמי", "רופא", "מומחה", "הוה", "שאני", "רבי", "אבהו", "דמוקמי", "ביה", "מיני", "בנפשייהו", "(שופטים", "טז,", "ל)", "תמות", "נפשי", "עם", "פלשתים"]

abbrev safe (expert targeted : Bool) := expert && !targeted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["דרבי", "יוחנן"]) else
  if p = «rabbi-abahu» then decide ((words.drop 6).take 1 = ["אבהו"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 2).take 3 = ["רופא", "מומחה", "הוה"]) ∧
    (safe e false = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 11).take 7 = ["שאני", "רבי", "אבהו", "דמוקמי", "ביה", "מיני", "בנפשייהו"]) ∧
    (safe true t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ExpertPhysicianException
