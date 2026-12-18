import VerifiedTalmud.Catalog
/-! 7a:7–9. The flag says whether the offering is for the Most High rather than for the owner. What befits the Most High is a burnt offering. -/
namespace Talmud.AppearingWithBurntOfferings
open Catalog

def paragraph7 : List String := ["איתיביה", "ולא", "יראו", "פני", "ריקם", "בזבחים", "אתה", "אומר", "בזבחים", "או", "אינו", "אלא", "בעופות", "ומנחות", "ודין", "הוא", "נאמרה", "חגיגה", "להדיוט", "ונאמרה", "ראייה", "לגבוה", "מה", "חגיגה", "האמורה", "להדיוט", "זבחים", "אף", "ראייה", "האמורה", "לגבוה", "זבחים"]
def paragraph8 : List String := ["ומה", "הן", "זבחים", "עולות", "אתה", "אומר", "עולות", "או", "אינו", "אלא", "שלמים", "ודין", "הוא", "נאמרה", "חגיגה", "להדיוט", "ונאמרה", "ראייה", "לגבוה", "מה", "חגיגה", "האמורה", "להדיוט", "בראוי", "לו", "אף", "ראייה", "האמורה", "לגבוה", "בראוי", "לו"]
def paragraph9 : List String := ["וכן", "בדין", "שלא", "יהא", "שולחנך", "מלא", "ושולחן", "רבך", "ריקם", "א\"ל", "בעיקר", "הרגל"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev offering2271 (forHighest : Bool) : String := if forHighest then "burnt" else "peace"

theorem textualCase  :
    ((words.drop 22).take 10 = ["מה", "חגיגה", "האמורה", "להדיוט", "זבחים", "אף", "ראייה", "האמורה", "לגבוה", "זבחים"]) ∧
    (offering2271 false = "peace") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 51).take 12 = ["מה", "חגיגה", "האמורה", "להדיוט", "בראוי", "לו", "אף", "ראייה", "האמורה", "לגבוה", "בראוי", "לו"]) ∧
    (offering2271 true = "burnt") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AppearingWithBurntOfferings
