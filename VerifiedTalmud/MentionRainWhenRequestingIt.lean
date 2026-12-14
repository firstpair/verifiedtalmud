import VerifiedTalmud.Catalog
/-! 2b:7–8. The first flag selects Rebbi’s view, the second that it is the season for requesting rain. Rabbi Eliezer allows the mention at any time, as with the resurrection of the dead. Rebbi stops mentioning when one stops requesting, so for him mention follows the season. He agrees with Rabbi Eliezer only in season. -/
namespace Talmud.MentionRainWhenRequestingIt
open Catalog

def paragraph7 : List String := ["א\"ר", "אליעזר", "הואיל", "וארבעת", "מינין", "הללו", "אינן", "באין", "אלא", "לרצות", "על", "המים", "וכשם", "שארבע", "מינין", "הללו", "אי", "אפשר", "בהם", "בלא", "מים", "כך", "אי", "אפשר", "לעולם", "בלא", "מים"]
def paragraph8 : List String := ["אמר", "לו", "ר'", "יהושע", "והלא", "גשמים", "בחג", "אינו", "אלא", "סימן", "קללה", "אמר", "לו", "ר'", "אליעזר", "אף", "אני", "לא", "אמרתי", "לשאול", "אלא", "להזכיר", "וכשם", "שתחיית", "המתים", "מזכיר", "כל", "השנה", "כולה", "ואינה", "אלא", "בזמנה", "כך", "מזכירים", "גבורות", "גשמים", "כל", "השנה", "ואינן", "אלא", "בזמנן", "לפיכך", "אם", "בא", "להזכיר", "כל", "השנה", "כולה", "מזכיר", "רבי", "אומר", "אומר", "אני", "משעה", "שמפסיק", "לשאלה", "כך", "מפסיק", "להזכרה"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayMention (rebbiView askingSeason : Bool) : Bool := if rebbiView then askingSeason else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["אליעזר", "הואיל"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 30).take 2 = ["יהושע", "והלא"]) else
  if p = «rabi» then decide ((words.drop 76).take 4 = ["רבי", "אומר", "אומר", "אני"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 21).take 6 = ["כך", "אי", "אפשר", "לעולם", "בלא", "מים"]) ∧
    (mayMention false s = true ∧ (mayMention r s = false → r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 80).take 6 = ["משעה", "שמפסיק", "לשאלה", "כך", "מפסיק", "להזכרה"]) ∧
    (mayMention true s = s ∧ (mayMention true s = mayMention false s ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MentionRainWhenRequestingIt
