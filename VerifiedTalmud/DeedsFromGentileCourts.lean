import VerifiedTalmud.Catalog
/-! 10b:9–10. The first flag marks gentile signatories, the second a bill of divorce or manumission. All documents are valid except these. The tanna states it categorically: sale or gift alike, the document is valid. -/
namespace Talmud.DeedsFromGentileCourts
open Catalog

def paragraph9 : List String := ["מתני׳", "כל", "השטרות", "העולים", "בערכאות", "של", "עובדי", "כוכבים", "אע\"פ", "שחותמיהם", "עובדי", "כוכבים", "כשירים", "חוץ", "מגיטי", "נשים", "ושחרורי", "עבדים", "ר\"ש", "אומר", "אף", "אלו", "כשירין", "לא", "הוזכרו", "אלא", "בזמן", "שנעשו", "בהדיוט:"]
def paragraph10 : List String := ["גמ׳", "קא", "פסיק", "ותני", "לא", "שנא", "מכר", "ל\"ש", "מתנה"]

def words : List String := paragraph9 ++ paragraph10
abbrev validDeed (gentileSigners divorceOrRelease : Bool) : Bool := !(gentileSigners && divorceOrRelease)

theorem textualCase (d : Bool) :
    ((words.drop 13).take 5 = ["חוץ", "מגיטי", "נשים", "ושחרורי", "עבדים"]) ∧
    (validDeed true true = false ∧ validDeed false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 30).take 6 = ["קא", "פסיק", "ותני", "לא", "שנא", "מכר"]) ∧
    (validDeed true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeedsFromGentileCourts
