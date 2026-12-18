import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 40a:1–2. The first flag says a forbidden union came within his reach, the second that he was saved from it. A miracle is performed for one who resisted. He pleaded weakness and escaped; he is the example of one who was tempted and resisted. -/
namespace Talmud.MiracleForOneWhoResisted
open Catalog

def paragraph1 : List String := ["נושאי", "קיסר", "שמרוני", "כל", "הלילה", "אמרו", "ליה", "שמא", "דבר", "ערוה", "בא", "לידך", "וניצלת", "הימנו", "דתנינא", "כל", "הבא", "דבר", "ערוה", "לידו", "וניצל", "הימנו", "עושין", "לו", "נס", "(תהלים", "קג,", "כ)", "גבורי", "כח", "עושי", "דברו", "לשמוע", "בקול", "דברו", "כגון", "רבי", "צדוק", "וחביריו"]
def paragraph2 : List String := ["ר'", "צדוק", "תבעתיה", "ההיא", "מטרוניתא", "אמר", "לה", "חלש", "לי", "ליבאי", "ולא", "מצינא", "איכא", "מידי", "למיכל", "אמרה", "ליה", "איכא", "דבר", "טמא", "אמר", "לה", "מאי", "נפקא", "מינה", "דעביד", "הא", "אכול", "הא", "שגרת", "תנורא", "קא", "מנחא", "ליה", "סליק", "ויתיב", "בגויה", "אמרה", "ליה", "מאי", "האי", "אמר", "לה", "דעביד", "הא", "נפיל", "בהא", "אמרה", "ליה", "אי", "ידעי", "כולי", "האי", "לא", "צערתיך"]

def words : List String := paragraph1 ++ paragraph2
abbrev miracle (tempted resisted : Bool) : Bool := tempted && resisted


def participant (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa1» then decide ((paragraph1.drop 0).take 3 = ["נושאי", "קיסר", "שמרוני"]) else
  if p = «rabbi-tzadok-kiddushin-40a» then decide ((paragraph2.drop 0).take 2 = ["ר'", "צדוק"]) else
  false

theorem textualCase (t r : Bool) :
    (participant «rabbi-hanina-b-pappa1» = true ∧
     participant «rabbi-tzadok-kiddushin-40a» = true) ∧
    (((words.drop 15).take 10 = ["כל", "הבא", "דבר", "ערוה", "לידו", "וניצל", "הימנו", "עושין", "לו", "נס"]) ∧
    (miracle t r = true ↔ t = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem consequence  :
    (participant «rabbi-hanina-b-pappa1» = true ∧
     participant «rabbi-tzadok-kiddushin-40a» = true) ∧
    (((words.drop 46).take 5 = ["חלש", "לי", "ליבאי", "ולא", "מצינא"]) ∧
    (miracle true true = true ∧ miracle true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MiracleForOneWhoResisted
