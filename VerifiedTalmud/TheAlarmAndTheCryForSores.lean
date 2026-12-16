import VerifiedTalmud.Catalog
/-! 80b:10–11. The first concerns a Shabbat alarm for sores. The other two concern a locked door and a deed for a house in Israel. It gives crying out alone. The tension is recorded before the following distinction between types of sores. -/
namespace Talmud.TheAlarmAndTheCryForSores
open Catalog

def paragraph10 : List String := ["מתריעין", "על", "החיכוך", "בשבת", "ודלת", "הננעלת", "לא", "במהרה", "תפתח", "והלוקח", "בית", "בארץ", "ישראל", "כותבין", "עליו", "אונו", "אפילו", "בשבת"]
def paragraph11 : List String := ["מיתיבי", "ושאר", "פורעניות", "המתרגשות", "ובאות", "על", "הצבור", "כגון", "חיכוך", "חגב", "זבוב", "צירעה", "ויתוש", "ושילוח", "נחשים", "ועקרבים", "לא", "היו", "מתריעין", "אלא", "צועקים"]

def words : List String := paragraph10 ++ paragraph11
abbrev reports385 := ["alarm","locked door","deed"]
abbrev response385 (objection : Bool) := if objection then "cry" else "alarm"

theorem textualCase  :
    ((words.drop 0).take 4 = ["מתריעין", "על", "החיכוך", "בשבת"] ∧
     (words.drop 4).take 5 = ["ודלת", "הננעלת", "לא", "במהרה", "תפתח"] ∧
     (words.drop 9).take 9 = ["והלוקח", "בית", "בארץ", "ישראל", "כותבין", "עליו", "אונו", "אפילו", "בשבת"]) ∧
    (reports385.length = 3 ∧ reports385.head? = some (response385 false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 6 = ["כגון", "חיכוך", "חגב", "זבוב", "צירעה", "ויתוש"] ∧
     (words.drop 34).take 5 = ["לא", "היו", "מתריעין", "אלא", "צועקים"]) ∧
    (response385 true = "cry" ∧ response385 true ≠ response385 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAlarmAndTheCryForSores
