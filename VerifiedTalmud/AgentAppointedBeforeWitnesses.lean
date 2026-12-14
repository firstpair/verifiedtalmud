import VerifiedTalmud.Catalog
/-! 104a:11–12. Either the victim appointed the court’s agent, or the victim sent and took his property from the agent’s hand. The second flag marks the hired worker of Rav Ḥisda’s alternative. Rabbi Elazar beside Rabbi Yoḥanan is taken as ben Pedat. -/
namespace Talmud.AgentAppointedBeforeWitnesses
open Catalog

def paragraph11 : List String := ["ולאפוקי", "מהאי", "תנא", "דתניא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "שליח", "בית", "דין", "שעשאו", "נגזל", "ולא", "עשאו", "גזלן", "או", "עשאו", "גזלן", "ושלח", "הלה", "ונטל", "את", "שלו", "מידו", "פטור"]
def paragraph12 : List String := ["רבי", "יוחנן", "ורבי", "אלעזר", "דאמרי", "תרוייהו", "שליח", "שעשאו", "בעדים", "הוי", "שליח", "וא\"ת", "משנתנו"]

def words : List String := paragraph11 ++ paragraph12
abbrev discharged (victimAppointed victimTook : Bool) := victimAppointed || victimTook
abbrev isAgent (beforeWitnesses hiredWorker : Bool) := beforeWitnesses || hiredWorker

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 4).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 29).take 2 = ["ורבי", "אלעזר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 12).take 5 = ["שעשאו", "נגזל", "ולא", "עשאו", "גזלן"] ∧
     (words.drop 20).take 7 = ["ושלח", "הלה", "ונטל", "את", "שלו", "מידו", "פטור"]) ∧
    (discharged false t = t ∧ discharged true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 33).take 5 = ["שליח", "שעשאו", "בעדים", "הוי", "שליח"]) ∧
    (isAgent true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AgentAppointedBeforeWitnesses
