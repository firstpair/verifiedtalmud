import VerifiedTalmud.Catalog
/-! 55b:2–3. The first flag selects Rabbi Eliezer; the second marks doubt whether he entered. Rabbi Eliezer appears only as an abbreviation and is not named. The first flag marks a doubt about entry; the second a doubt about contact. Only doubt about entry is pure. -/
namespace Talmud.DoubtfulEntryIntoTheValley
open Catalog

def paragraph2 : List String := ["טומאה", "מאי", "היא", "דתנן", "הנכנס", "לבקעה", "בימות", "הגשמים", "וטומאה", "בשדה", "פלונית", "ואמר", "הלכתי", "למקום", "הלז", "ואיני", "יודע", "אם", "נכנסתי", "לאותו", "מקום", "ואם", "לאו", "ר\"א", "מטהר", "וחכמים", "מטמאין"]
def paragraph3 : List String := ["שהיה", "ר\"א", "אומר", "ספק", "ביאה", "טהור", "ספק", "מגע", "טומאה", "טמא"]

def words : List String := paragraph2 ++ paragraph3
abbrev pure (eliezer doubtEntry : Bool) : Bool := eliezer && doubtEntry
abbrev eliezerRule (doubtEntry doubtTouch : Bool) : Bool := doubtEntry && !doubtTouch

theorem textualCase (d : Bool) :
    ((words.drop 25).take 2 = ["וחכמים", "מטמאין"]) ∧
    (pure false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t : Bool) :
    ((words.drop 30).take 7 = ["ספק", "ביאה", "טהור", "ספק", "מגע", "טומאה", "טמא"]) ∧
    (eliezerRule true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.DoubtfulEntryIntoTheValley
