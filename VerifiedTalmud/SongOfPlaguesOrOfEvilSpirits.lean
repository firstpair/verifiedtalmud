import VerifiedTalmud.Catalog
/-! 15b:8–9. Name 1 is “plagues”, name 0 “evil spirits”. The one who says plagues cites verse 10, “nor shall any plague come near”; the other cites verse 7. The flags mark harps and lyres (cymbals too were played). The song of thanksgiving was accompanied by the instruments named. -/
namespace Talmud.SongOfPlaguesOrOfEvilSpirits
open Catalog

def paragraph8 : List String := ["ובשיר:", "ת\"ר", "שיר", "של", "תודה", "בכנורות", "ובנבלים", "ובצלצלים", "על", "כל", "פינה", "ופינה", "ועל", "כל", "אבן", "גדולה", "שבירושלים", "ואומר", "(תהלים", "ל,", "ב)", "ארוממך", "ה'", "כי", "דליתני", "וגו'", "ושיר", "של", "פגעים", "ויש", "אומרין", "שיר", "של", "נגעים"]
def paragraph9 : List String := ["מאן", "דאמר", "דנגעים", "דכתיב", "(תהלים", "צא,", "י)", "ונגע", "לא", "יקרב", "באהלך", "ומאן", "דאמר", "פגעים", "דכתיב", "(תהלים", "צא,", "ז)", "יפול", "מצדך", "אלף"]

def words : List String := paragraph8 ++ paragraph9
abbrev songName (verse : Nat) : Nat := if verse = 10 then 1 else 0
abbrev withInstruments (harps lyres : Bool) : Bool := harps && lyres

theorem textualCase (v : Nat) :
    ((words.drop 34).take 4 = ["מאן", "דאמר", "דנגעים", "דכתיב"]) ∧
    (v = 10 → songName v = 1) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

theorem consequence (l : Bool) :
    ((words.drop 5).take 3 = ["בכנורות", "ובנבלים", "ובצלצלים"]) ∧
    (withInstruments true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SongOfPlaguesOrOfEvilSpirits
