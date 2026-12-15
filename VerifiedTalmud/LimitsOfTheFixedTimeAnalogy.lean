import VerifiedTalmud.Catalog
/-! 9a:10–11. Track the school’s fixed-time comparison with no distinguishing objection yet raised. This models support for the inference. Mark frequency for the New Moon source and breadth of atonement for Yom Kippur. The passage continues the inquiry. -/
namespace Talmud.LimitsOfTheFixedTimeAnalogy
open Catalog

def paragraph10 : List String := ["ונכפר", "נמי", "אפי'", "בשאר", "עבירות", "תנא", "דבי", "ר'", "ישמעאל", "הואיל", "וזה", "בא", "בזמן", "קבוע", "וזה", "בא", "בזמן", "קבוע", "מה", "זה", "אינו", "מכפר", "אלא", "על", "טומאת", "מקדש", "וקדשיו", "אף", "זה", "אינו", "מכפר", "אלא", "על", "טומאת", "מקדש", "וקדשיו"]
def paragraph11 : List String := ["אשכחן", "שעירי", "ראשי", "חדשים", "שעירי", "הרגלים", "מנלן", "וכי", "תימא", "הא", "נמי", "כדתנא", "דבי", "ר'", "ישמעאל", "איכא", "למיפרך", "אי", "מדראש", "חדש", "שכן", "תדיר", "אי", "מדיום", "הכפורים", "שכן", "מרובה", "כפרתו", "וכי", "תימא"]

def words : List String := paragraph10 ++ paragraph11
abbrev unopposed (fixed frequent broad : Bool) := fixed && !frequent && !broad

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 7).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 13 = ["תנא", "דבי", "ר'", "ישמעאל", "הואיל", "וזה", "בא", "בזמן", "קבוע", "וזה", "בא", "בזמן", "קבוע"] ∧
     (words.drop 27).take 9 = ["אף", "זה", "אינו", "מכפר", "אלא", "על", "טומאת", "מקדש", "וקדשיו"]) ∧
    (unopposed f false false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 40).take 3 = ["שעירי", "הרגלים", "מנלן"] ∧
     (words.drop 53).take 11 = ["אי", "מדראש", "חדש", "שכן", "תדיר", "אי", "מדיום", "הכפורים", "שכן", "מרובה", "כפרתו"]) ∧
    (unopposed true true false = false ∧ unopposed true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LimitsOfTheFixedTimeAnalogy
