import VerifiedTalmud.Catalog
/-! 67b:5–6. The flags mark an enclosure of two beit se’a or less and an opening into the alley. Rav Huna answers Rava bar Ḥaklai: up to two beit se’a it forbids, beyond that it does not. Rava bar Ḥaklai has no catalog entry. The flags mark a partition and throwing from the public domain. Ulla, citing Rabbi Yoḥanan: it is a partition lacking residents, so the thrower is liable. -/
namespace Talmud.GentileEnclosureAndThrowing
open Catalog

def paragraph5 : List String := ["בעא", "מיניה", "רבא", "בר", "חקלאי", "מרב", "הונא", "פתוח", "לקרפף", "מהו", "א\"ל", "הרי", "אמרו", "בית", "סאתים", "אוסר", "יותר", "מבית", "סאתים", "אינו", "אוסר"]
def paragraph6 : List String := ["אמר", "עולא", "אמר", "רבי", "יוחנן", "קרפף", "יותר", "מבית", "סאתים", "שלא", "הוקף", "לדירה", "ואפילו", "כור", "ואפילו", "כוריים", "הזורק", "לתוכו", "חייב", "מ\"ט", "מחיצה", "היא", "אלא", "שמחוסרת", "דיורין"]

def words : List String := paragraph5 ++ paragraph6
abbrev gentileForbids (upToTwo opensToAlley : Bool) := upToTwo && opensToAlley
abbrev liable (partition fromPublic : Bool) := partition && fromPublic

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 5).take 2 = ["מרב", "הונא"]) else
  if p = «ulla» then decide ((words.drop 22).take 1 = ["עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 2 = ["יוחנן", "קרפף"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 5 = ["הרי", "אמרו", "בית", "סאתים", "אוסר"]) ∧
    (gentileForbids true true = true ∧ gentileForbids false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 37).take 3 = ["הזורק", "לתוכו", "חייב"]) ∧
    (liable true true = true ∧ liable false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.GentileEnclosureAndThrowing
