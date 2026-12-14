import VerifiedTalmud.Catalog
/-! 81b:14–15. The first flag means it was placed outside before inside; the second selects Rabbi Akiva’s view rather than the Sages’. The flags mark a sin offering and a guilt offering. -/
namespace Talmud.InsideAndOutsideBlood
open Catalog

def paragraph14 : List String := ["מתני׳", "הניתנין", "בפנים", "שנתערבו", "בניתנין", "בחוץ", "ישפכו", "לאמה", "נתן", "בחוץ", "וחזר", "ונתן", "בפנים", "כשר"]
def paragraph15 : List String := ["בפנים", "וחזר", "ונתן", "בחוץ", "רבי", "עקיבא", "פוסל", "וחכמים", "מכשירים", "שר\"ע", "אומר", "כל", "דמים", "שנכנסו", "לכפר", "בהיכל", "פסולין", "וחכמים", "אומרים", "חטאת", "בלבד", "רבי", "אליעזר", "אומר", "אף", "האשם", "שנאמר", "(ויקרא", "ז,", "ז)", "כחטאת", "כאשם:"]

def words : List String := paragraph14 ++ paragraph15
abbrev valid (outsideFirst akiva : Bool) := outsideFirst || !akiva
abbrev eliezerDisqualifies (sinOffering guiltOffering : Bool) := sinOffering || guiltOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 18).take 2 = ["רבי", "עקיבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 35).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 6 = ["נתן", "בחוץ", "וחזר", "ונתן", "בפנים", "כשר"]) ∧
    (valid o true = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 35).take 5 = ["רבי", "אליעזר", "אומר", "אף", "האשם"]) ∧
    (eliezerDisqualifies false g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.InsideAndOutsideBlood
