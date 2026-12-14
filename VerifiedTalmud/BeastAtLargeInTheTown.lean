import VerifiedTalmud.Catalog
/-! 22a:9–12. The first flag marks a beast seen in town, the second by day. The baraita: in town it is at large, in the field it is not. The flags are as above. Read the clauses together: in town by day it is at large; in town at night it is not; in the field it is not even by day. -/
namespace Talmud.BeastAtLargeInTheTown
open Catalog

def paragraph9 : List String := ["ועל", "חיה", "וכו'", "ת\"ר", "חיה", "רעה", "שאמרו", "בזמן", "שהיא", "משולחת", "מתריעין", "עליה", "אינה", "משולחת", "אין", "מתריעין", "עליה", "אי", "זו", "היא", "משולחת", "ואי", "זו", "היא", "שאינה", "משולחת", "נראית", "בעיר", "משולחת", "בשדה", "אינה", "משולחת", "ביום", "משולחת", "בלילה", "אינה", "משולחת"]
def paragraph10 : List String := ["ראתה", "שני", "בני", "אדם", "ורצתה", "אחריהן", "משולחת", "נחבאת", "מפניהן", "אינה", "משולחת", "טרפה", "שני", "בני", "אדם", "ואכלה", "אחד", "מהן", "משולחת", "אכלה", "שניהן", "אינה", "משולחת", "עלתה", "לגג", "ונטלה", "תינוק", "מעריסה", "משולחת"]
def paragraph11 : List String := ["הא", "גופה", "קשיא", "אמרת", "נראתה", "בעיר", "משולחת", "לא", "שנא", "ביום", "ולא", "שנא", "בלילה", "והדר", "אמרת", "ביום", "משולחת", "בלילה", "אינה", "משולחת"]
def paragraph12 : List String := ["לא", "קשיא", "הכי", "קאמר", "נראתה", "בעיר", "ביום", "משולחת", "בעיר", "בלילה", "אינה", "משולחת", "אי", "נמי", "בשדה", "[אפילו]", "ביום", "[אינה]", "משולחת", "(בשדה", "בלילה", "אינה", "משולחת)"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev atLarge (inTown byDay : Bool) := inTown && byDay

theorem textualCase (x : Bool) :
    ((words.drop 26).take 6 = ["נראית", "בעיר", "משולחת", "בשדה", "אינה", "משולחת"]) ∧
    (atLarge true true = true ∧ atLarge false true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (d : Bool) :
    ((words.drop 90).take 8 = ["נראתה", "בעיר", "ביום", "משולחת", "בעיר", "בלילה", "אינה", "משולחת"]) ∧
    (atLarge true false = false ∧ atLarge false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BeastAtLargeInTheTown
