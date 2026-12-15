import VerifiedTalmud.Catalog
/-! 95b:13–15. The first flag marks shewbread already removed from the Table, the second loaves placed on it today. The verse says the bread given was taken from before the Lord, that is, removed from the Table. He argued that the removed bread, no longer subject to misuse, is like non-sacred food, and asked even for the bread consecrated today. -/
namespace Talmud.ShewbreadForDavid
open Catalog

def paragraph13 : List String := ["ומי", "מצית", "אמרת", "דבשעת", "אפייה", "אשכחינהו", "והכתיב", "(שמואל", "א", "כא,", "ז)", "ויתן", "לו", "הכהן", "קודש", "כי", "לא", "היה", "שם", "לחם", "כי", "אם", "לחם", "הפנים", "המוסרים", "מלפני", "ה'"]
def paragraph14 : List String := ["אלא", "מאי", "דרך", "חול", "דקא", "אמר", "להו", "הכי", "קא", "אמרו", "ליה", "ליכא", "לחם", "כי", "אם", "לחם", "הפנים", "המוסרים", "מלפני", "ה'"]
def paragraph15 : List String := ["אמר", "להו", "לא", "מיבעיא", "האי", "דכיון", "דנפק", "ליה", "ממעילה", "דרך", "חול", "הוא", "אלא", "אפילו", "האיך", "נמי", "דהיום", "יקדש", "בכלי", "הבו", "ליה", "דליכול"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev mayGive (removedFromTable placedToday : Bool) : Bool := removedFromTable || placedToday

theorem textualCase (t : Bool) :
    ((words.drop 15).take 10 = ["כי", "לא", "היה", "שם", "לחם", "כי", "אם", "לחם", "הפנים", "המוסרים"]) ∧
    (mayGive true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    ((words.drop 59).take 10 = ["אלא", "אפילו", "האיך", "נמי", "דהיום", "יקדש", "בכלי", "הבו", "ליה", "דליכול"]) ∧
    (mayGive false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShewbreadForDavid
