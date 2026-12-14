import VerifiedTalmud.Catalog
/-! 25a:10–12. Only when there is time left to eat an olive-bulk roasted; Rabbi Akiva allows raw meat. The first flag marks Rabbi Akiva’s view, the second the time for roasting. Flay and cut before eating meat; the flags mark flaying and cutting. -/
namespace Talmud.EndangeredAnimalOnAFestival
open Catalog

def paragraph10 : List String := ["מתני׳", "בהמה", "מסוכנת", "לא", "ישחוט", "אלא", "אם", "כן", "יש", "שהות", "ביום", "לאכול", "ממנה", "כזית", "צלי", "ר\"ע", "אומר", "אפילו", "כזית", "חי", "מבית", "טביחתה"]
def paragraph11 : List String := ["שחטה", "בשדה", "לא", "יביאנה", "במוט", "ובמוטה", "אבל", "מביא", "בידו", "אברים", "אברים:"]
def paragraph12 : List String := ["גמ׳", "אמר", "רמי", "בר", "אבא", "הפשט", "ונתוח", "בעולה", "והוא", "הדין", "לקצבים", "מכאן", "למדה", "תורה", "דרך", "ארץ", "שלא", "יאכל", "אדם", "בשר", "קודם", "הפשט", "ונתוח"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev maySlaughter (akivaView timeForRoast : Bool) := timeForRoast || akivaView
abbrev properOrder (flayed cut : Bool) := flayed && cut

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 15).take 2 = ["ר\"ע", "אומר"]) else
  if p = «rami-b-abba» then decide ((words.drop 35).take 3 = ["רמי", "בר", "אבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rami-b-abba» = true ∧
     (words.drop 5).take 10 = ["אלא", "אם", "כן", "יש", "שהות", "ביום", "לאכול", "ממנה", "כזית", "צלי"]) ∧
    (maySlaughter false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rami-b-abba» = true ∧
     (words.drop 38).take 3 = ["הפשט", "ונתוח", "בעולה"]) ∧
    (properOrder false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.EndangeredAnimalOnAFestival
