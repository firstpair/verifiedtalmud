import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 67a:2. The flags mark that she gathered barley between horses’ hooves and that it was in Acco. He swears by both. The flags mark that the verse says “gdiyotayikh” and that it is read as bodies, not kids. He reads it as “your bodies”, applied to her humiliation. -/
namespace Talmud.BarleyBetweenTheHooves
open Catalog

def words : List String := ["תניא", "אמר", "ר'", "אלעזר", "ברבי", "צדוק", "אראה", "בנחמה", "אם", "לא", "ראיתיה", "שהיתה", "מלקטת", "שעורים", "מבין", "טלפי", "סוסים", "בעכו", "קראתי", "עליה", "מקרא", "זה", "(שיר", "השירים", "א,", "ח)", "אם", "לא", "תדעי", "לך", "היפה", "בנשים", "צאי", "לך", "בעקבי", "הצאן", "ורעי", "את", "גדיותיך", "אל", "תקרי", "גדיותיך", "אלא", "גויותיך:"]

abbrev sawHerGleaning (barley inAcco : Bool) : Bool := barley && inAcco
abbrev readsBodies (gdiyotayikh notKids : Bool) : Bool := gdiyotayikh && notKids


def participant (p : Person) : Bool :=
  if p = «elazar-ben-tzadok-unspecified» then decide ((words.drop 2).take 4 = ["ר'", "אלעזר", "ברבי", "צדוק"]) else
  if p = «nakdimon» then decide ((words.drop 10).take 1 = ["ראיתיה"]) else
  false

theorem textualCase (b a : Bool) :
    (participant «elazar-ben-tzadok-unspecified» = true ∧
     participant «nakdimon» = true) ∧
    (((words.drop 11).take 7 = ["שהיתה", "מלקטת", "שעורים", "מבין", "טלפי", "סוסים", "בעכו"]) ∧
    (sawHerGleaning b a = true ↔ b = true ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

theorem consequence (g n : Bool) :
    (participant «elazar-ben-tzadok-unspecified» = true ∧
     participant «nakdimon» = true) ∧
    (((words.drop 39).take 4 = ["אל", "תקרי", "גדיותיך", "אלא"]) ∧
    (readsBodies g n = true ↔ g = true ∧ n = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases n <;> decide

end Talmud.BarleyBetweenTheHooves
