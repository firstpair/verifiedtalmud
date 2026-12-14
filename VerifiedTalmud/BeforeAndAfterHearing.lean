import VerifiedTalmud.Catalog
/-! 39a:13–14. Assign each statement to a time before or after he heard the teaching from Rabbi Yoḥanan. The flags record the intention of the one performing the rite and of the owner. -/
namespace Talmud.BeforeAndAfterHearing
open Catalog

def paragraph13 : List String := ["בשלמא", "פנים", "לר\"ש", "בן", "לקיש", "לא", "קשיא", "הא", "מקמי", "דשמעה", "מרבי", "יוחנן", "הא", "לבתר", "דשמעה", "מרבי", "יוחנן", "אלא", "חוץ", "קשיא", "לרבי", "יוחנן"]
def paragraph14 : List String := ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "בארבע", "עבודות", "וה\"ק", "ומה", "במקום", "שמחשבה", "פוסלת", "במוקדשין", "בארבע", "עבודות", "אין", "הכל", "הולך", "אלא", "אחר", "העובד"]

def words : List String := paragraph13 ++ paragraph14
abbrev stance (afterHearing : Bool) := afterHearing
abbrev follows (officiant : Bool) (_owner : Bool) := officiant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 2 = ["בן", "לקיש"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 10 = ["הא", "מקמי", "דשמעה", "מרבי", "יוחנן", "הא", "לבתר", "דשמעה", "מרבי", "יוחנן"]) ∧
    (stance a ≠ stance b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (o a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 38).take 6 = ["אין", "הכל", "הולך", "אלא", "אחר", "העובד"]) ∧
    (follows o a = follows o b) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> cases b <;> decide

end Talmud.BeforeAndAfterHearing
