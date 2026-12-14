import VerifiedTalmud.Catalog
/-! 113a:16. The flags record the discovery of bones and a successful objection. The source says the decree was sought and reports Rabbi Yehoshua’s protest. The protest appeals to the dead of the flood and of Nebuchadnezzar. The model records only that an accepted objection prevents the decree. -/
namespace Talmud.BonesInWoodChamber
open Catalog

def words : List String := ["איתיבי'", "רבי", "יוחנן", "לריש", "לקיש", "פעם", "אחד", "מצאו", "עצמות", "בלשכת", "דיר", "העצים", "ובקשו", "לגזור", "טומאה", "על", "ירושלים", "עמד", "רבי", "יהושע", "על", "רגליו", "ואמר", "לא", "בושה", "וכלימה", "היא", "לנו", "שנגזור", "טומאה", "על", "עיר", "אבותינו", "איה", "מתי", "מבול", "איה", "מתי", "נבוכדנצר"]

abbrev decreed (found objection : Bool) := found && !objection

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 2 = ["לריש", "לקיש"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 19).take 1 = ["יהושע"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 38).take 1 = ["נבוכדנצר"]) else
  false

theorem textualCase (f o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 7).take 10 = ["מצאו", "עצמות", "בלשכת", "דיר", "העצים", "ובקשו", "לגזור", "טומאה", "על", "ירושלים"]) ∧
    (decreed f o = true ↔ f = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 17).take 5 = ["עמד", "רבי", "יהושע", "על", "רגליו"] ∧
     (words.drop 33).take 6 = ["איה", "מתי", "מבול", "איה", "מתי", "נבוכדנצר"]) ∧
    (decreed f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BonesInWoodChamber
