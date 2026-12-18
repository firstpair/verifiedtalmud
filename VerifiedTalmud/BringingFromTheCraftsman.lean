import VerifiedTalmud.Catalog
/-! 13b:1–2. The flag says whether it is for the festival. As first answered. -/
namespace Talmud.BringingFromTheCraftsman
open Catalog

def paragraph1 : List String := ["והתניא", "מביאין", "כלים", "מבית", "האומן", "כגון", "כד", "מבית", "הכדר", "וכוס", "מבית", "הזגג", "אבל", "לא", "צמר", "מבית", "הצבע", "ולא", "כלים", "מבית", "האומן", "ואם", "אין", "לו", "מה", "יאכל", "נותן", "לו", "שכרו", "ומניחו", "אצלו", "ואם", "אינו", "מאמינו", "מניחו", "בבית", "הסמוך", "לו", "ואם", "חושש", "להם", "שמא", "יגנבו", "(מפנן", "לחצר", "אחרת", "ואם", "אינו", "מאמינו)", "מביאן", "בצנעה", "בתוך", "ביתו"]
def paragraph2 : List String := ["תרצת", "מביאין", "מוליכין", "קשיא", "דקתני", "אין", "מביאין", "וכל", "שכן", "שאין", "מוליכין", "אלא", "מחוורתא", "כדשניין", "מעיקרא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev bring3186 (forFestival : Bool) : Bool := forFestival

theorem textualCase  :
    ((words.drop 1).take 8 = ["מביאין", "כלים", "מבית", "האומן", "כגון", "כד", "מבית", "הכדר"]) ∧
    (bring3186 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 64).take 4 = ["אלא", "מחוורתא", "כדשניין", "מעיקרא:"]) ∧
    (bring3186 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BringingFromTheCraftsman
