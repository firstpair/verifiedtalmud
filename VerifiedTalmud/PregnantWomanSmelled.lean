import VerifiedTalmud.Catalog
/-! 82a:8–9. The flag says whether idolatry is at stake; fed. Three sins. -/
namespace Talmud.PregnantWomanSmelled
open Catalog

def paragraph8 : List String := ["מתני׳", "עוברה", "שהריחה", "מאכילין", "אותה", "עד", "שתשיב", "נפשה", "חולה", "מאכילין", "אותו", "ע\"פ", "בקיאין", "ואם", "אין", "שם", "בקיאין", "מאכילין", "אותו", "על", "פי", "עצמו", "עד", "שיאמר", "די"]
def paragraph9 : List String := ["גמ׳", "ת\"ר", "עוברה", "שהריחה", "בשר", "קודש", "או", "בשר", "חזיר", "תוחבין", "לה", "כוש", "ברוטב", "ומניחין", "לה", "על", "פיה", "אם", "נתיישבה", "דעתה", "מוטב", "ואם", "לאו", "מאכילין", "אותה", "רוטב", "עצמה", "ואם", "נתיישבה", "דעתה", "מוטב", "ואם", "לאו", "מאכילין", "אותה", "שומן", "עצמו", "שאין", "לך", "דבר", "שעומד", "בפני", "פקוח", "נפש", "חוץ", "מע\"ז", "וגילוי", "עריות", "ושפיכות", "דמים"]

def words : List String := paragraph8 ++ paragraph9
abbrev fed4478 (idolatry : Bool) : Bool := !idolatry

theorem textualCase  :
    ((words.drop 1).take 7 = ["עוברה", "שהריחה", "מאכילין", "אותה", "עד", "שתשיב", "נפשה"]) ∧
    (fed4478 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 62).take 13 = ["שאין", "לך", "דבר", "שעומד", "בפני", "פקוח", "נפש", "חוץ", "מע\"ז", "וגילוי", "עריות", "ושפיכות", "דמים"]) ∧
    (fed4478 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PregnantWomanSmelled
