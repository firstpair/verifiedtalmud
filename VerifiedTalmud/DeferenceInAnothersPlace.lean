import VerifiedTalmud.Catalog
/-! 14a:13–14. He acted one way in one place and the other way in another. He held like Rabbi Yehoshua ben Levi that it is permitted, and refrained only in Rabbi Yoḥanan’s place, out of respect. -/
namespace Talmud.DeferenceInAnothersPlace
open Catalog

def paragraph13 : List String := ["והאי", "מאי", "קושיא", "ולא", "אמרינן", "מקומות", "שאני", "אנן", "הכי", "קאמרינן", "ר'", "אבהו", "היכי", "עביד", "הכא", "הכי", "והיכי", "עביד", "הכא", "הכי"]
def paragraph14 : List String := ["רבי", "אבהו", "כר'", "יהושע", "בן", "לוי", "סבירא", "ליה", "וכי", "מקלע", "לאתריה", "דרבי", "יוחנן", "לא", "הוה", "מטלטל", "משום", "כבודו", "דרבי", "יוחנן", "והאיכא", "שמעא", "דמודע", "ליה", "לשמעא"]

def words : List String := paragraph13 ++ paragraph14
abbrev carries (holdsPermitted inYohanansPlace : Bool) := holdsPermitted && !inYohanansPlace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 20).take 2 = ["רבי", "אבהו"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 23).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 3 = ["לאתריה", "דרבי", "יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 8 = ["היכי", "עביד", "הכא", "הכי", "והיכי", "עביד", "הכא", "הכי"]) ∧
    (carries true false = true ∧ carries true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (h p : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 7 = ["לא", "הוה", "מטלטל", "משום", "כבודו", "דרבי", "יוחנן"]) ∧
    (carries h p = true ↔ h = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

end Talmud.DeferenceInAnothersPlace
