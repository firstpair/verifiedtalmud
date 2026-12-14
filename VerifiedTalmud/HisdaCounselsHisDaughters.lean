import VerifiedTalmud.Catalog
/-! 140b:15–16. Rav Ḥisda advises his daughters, for modesty, not to eat bread in front of their husbands. The first flag is eating bread; the second that the husband is present. He advises against vegetables and dates, and beer, at night. The first flag marks such a food; the second the night. -/
namespace Talmud.HisdaCounselsHisDaughters
open Catalog

def paragraph15 : List String := ["אמר", "להו", "רב", "חסדא", "לבנתיה", "תיהוי", "צניעתן", "באפי", "גברייכו", "לא", "תיכלון", "נהמא", "באפי", "גברייכו"]
def paragraph16 : List String := ["לא", "תיכלון", "ירקא", "בליליא", "לא", "תיכלון", "תמרי", "בליליא", "ולא", "תשתון", "שיכרא", "בליליא", "ולא", "תיפנון", "היכא", "דמפני", "גברייכו"]

def words : List String := paragraph15 ++ paragraph16
abbrev advisedAgainst (eatsBread beforeHusband : Bool) := eatsBread && beforeHusband
abbrev nightAvoid (vegOrDates atNight : Bool) := vegOrDates && atNight

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 4 = ["אמר", "להו", "רב", "חסדא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 9).take 5 = ["לא", "תיכלון", "נהמא", "באפי", "גברייכו"]) ∧
    (advisedAgainst true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 14).take 8 = ["לא", "תיכלון", "ירקא", "בליליא", "לא", "תיכלון", "תמרי", "בליליא"]) ∧
    (nightAvoid v true = v ∧ nightAvoid v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.HisdaCounselsHisDaughters
