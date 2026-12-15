import VerifiedTalmud.Catalog
/-! 67a:2. The flags mark that she gathered barley between horses’ hooves and that it was in Acco. He swears by both. He is left unnamed because the catalog’s two entries for Rabbi Elazar ben Tzadok are not yet told apart; the woman, Nakdimon ben Guryon’s daughter, is named only in the English. The flags mark that the verse says “gdiyotayikh” and that it is read as bodies, not kids. He reads it as “your bodies”, applied to her humiliation. -/
namespace Talmud.BarleyBetweenTheHooves
open Catalog

def words : List String := ["תניא", "אמר", "ר'", "אלעזר", "ברבי", "צדוק", "אראה", "בנחמה", "אם", "לא", "ראיתיה", "שהיתה", "מלקטת", "שעורים", "מבין", "טלפי", "סוסים", "בעכו", "קראתי", "עליה", "מקרא", "זה", "(שיר", "השירים", "א,", "ח)", "אם", "לא", "תדעי", "לך", "היפה", "בנשים", "צאי", "לך", "בעקבי", "הצאן", "ורעי", "את", "גדיותיך", "אל", "תקרי", "גדיותיך", "אלא", "גויותיך:"]

abbrev sawHerGleaning (barley inAcco : Bool) : Bool := barley && inAcco
abbrev readsBodies (gdiyotayikh notKids : Bool) : Bool := gdiyotayikh && notKids

theorem textualCase (b a : Bool) :
    ((words.drop 11).take 7 = ["שהיתה", "מלקטת", "שעורים", "מבין", "טלפי", "סוסים", "בעכו"]) ∧
    (sawHerGleaning b a = true ↔ b = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

theorem consequence (g n : Bool) :
    ((words.drop 39).take 4 = ["אל", "תקרי", "גדיותיך", "אלא"]) ∧
    (readsBodies g n = true ↔ g = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases n <;> decide

end Talmud.BarleyBetweenTheHooves
