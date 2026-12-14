import VerifiedTalmud.Catalog
/-! 16a:2–3. The Mishnah’s clause introduces the story. The first flag says the sections were recited in order. He goes to the study hall to hear a teaching and report it; he finds a reciter before Rabbi Yoḥanan. Rabbi Elazar is taken as Rabbi Elazar ben Pedat. -/
namespace Talmud.CanopyAndStudyHall
open Catalog

def paragraph2 : List String := ["הקורא", "למפרע", "לא", "יצא", "וכו':"]
def paragraph3 : List String := ["רבי", "אמי", "ורבי", "אסי", "הוו", "קא", "קטרין", "ליה", "גננא", "לר'", "אלעזר", "אמר", "להו", "אדהכי", "והכי", "איזיל", "ואשמע", "מלתא", "דבי", "מדרשא", "ואיתי", "ואימא", "לכו", "אזל", "אשכחיה", "לתנא", "דקתני", "קמיה", "דר'", "יוחנן"]

def words : List String := paragraph2 ++ paragraph3
abbrev fulfilled (inOrder completed : Bool) := inOrder && completed
abbrev bringsBack (wentToHall heardTeaching : Bool) := wentToHall && heardTeaching

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 5).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 7).take 2 = ["ורבי", "אסי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 15).take 3 = ["אלעזר", "אמר", "להו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 34).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["הקורא", "למפרע", "לא", "יצא"]) ∧
    (fulfilled false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 8 = ["איזיל", "ואשמע", "מלתא", "דבי", "מדרשא", "ואיתי", "ואימא", "לכו"]) ∧
    (bringsBack true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.CanopyAndStudyHall
