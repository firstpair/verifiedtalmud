import VerifiedTalmud.Catalog
/-! 15b:1–4. Apply Reish Lakish’s prohibition as a material constraint independent of the schedule. False denotes the eve and true the festival after slaughter. The loaves become sacred only on the latter date. -/
namespace Talmud.FestivalLoavesAndConsecrationTiming
open Catalog

def paragraph1 : List String := ["וכי", "תימא", "דמחמיץ", "להו", "לשירים", "ומקדש", "בהו", "והכתיב", "(ויקרא", "ו,", "י)", "לא", "תאפה", "חמץ", "חלקם", "ואמר", "ריש", "לקיש", "אפילו", "חלקם", "לא", "תאפה", "חמץ"]
def paragraph2 : List String := ["אלמה", "לא", "אפשר", "דמקדש", "בשתי", "הלחם", "בעצרת", "משום", "דלא", "אפשר"]
def paragraph3 : List String := ["היכי", "ניעביד", "נבנייה", "מאתמול", "וניקדשיה", "מאתמול", "שתי", "הלחם", "בשחיטת", "כבשים", "הוא", "דקדשי"]
def paragraph4 : List String := ["נבנייה", "מאתמול", "וניקדשיה", "האידנא", "בעינן", "קידוש", "בשעת", "הבנין"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev usable (permitted sanctified atBuilding : Bool) := permitted && sanctified && atBuilding

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 8 = ["ואמר", "ריש", "לקיש", "אפילו", "חלקם", "לא", "תאפה", "חמץ"]) ∧
    (usable false s t = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (festival : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 39).take 6 = ["שתי", "הלחם", "בשחיטת", "כבשים", "הוא", "דקדשי"] ∧
     (words.drop 49).take 4 = ["בעינן", "קידוש", "בשעת", "הבנין"]) ∧
    (usable true festival (!festival) = false ∧ usable true festival true = festival) := by
  refine ⟨by decide, ?_⟩
  cases festival <;> decide

end Talmud.FestivalLoavesAndConsecrationTiming
