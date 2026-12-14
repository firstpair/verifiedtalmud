import VerifiedTalmud.Catalog
/-! 55b:20–21. The first flag marks hoof hide, the second hide counted as flesh. He answers that it saves, and explains that the list of hides like flesh speaks of one hide only. The first flag marks the hide beneath the tail, the second intent to burn it beyond its time, which makes the offering piggul with karet. -/
namespace Talmud.HideOfTheHoovesAndTheTail
open Catalog

def paragraph20 : List String := ["בעא", "מיניה", "רבי", "אסי", "מרבי", "יוחנן", "עור", "בית", "הפרסות", "מהו", "שיציל", "בגלודה", "אמר", "ליה", "מציל", "אמר", "ליה", "למדתנו", "רבינו", "אלו", "שעורותיהן", "כבשרן", "עור", "בית", "הפרסות", "אמר", "ליה", "אל", "תקניטני", "שבלשון", "יחיד", "אני", "שונה", "אותה"]
def paragraph21 : List String := ["דתניא", "השוחט", "את", "העולה", "להקטיר", "כזית", "מעור", "של", "תחת", "האליה", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פגול", "וחייבין", "עליו", "כרת"]

def words : List String := paragraph20 ++ paragraph21
abbrev hoofHideSaves (hoofHide countedAsFlesh : Bool) := hoofHide && !countedAsFlesh
abbrev piggulWithKaret (underTail outsideTime : Bool) := underTail && outsideTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 0).take 4 = ["בעא", "מיניה", "רבי", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["מרבי", "יוחנן", "עור"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 9 = ["עור", "בית", "הפרסות", "מהו", "שיציל", "בגלודה", "אמר", "ליה", "מציל"]) ∧
    (hoofHideSaves true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 6 = ["להקטיר", "כזית", "מעור", "של", "תחת", "האליה"]) ∧
    (piggulWithKaret true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.HideOfTheHoovesAndTheTail
