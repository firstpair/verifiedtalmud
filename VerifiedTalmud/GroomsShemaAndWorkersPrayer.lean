import VerifiedTalmud.Catalog
/-! 16a:8–9. From the first night until after Shabbat if he has not consummated the marriage; the second flag marks consummation. Rabban Gamliel, who recited anyway, is named only by abbreviation and is not modeled. Workers pray atop an olive or a fig tree; from other trees, and a householder always, must come down. -/
namespace Talmud.GroomsShemaAndWorkersPrayer
open Catalog

def paragraph8 : List String := ["חתן", "פטור", "מק\"ש", "לילה", "הראשונה", "ועד", "מוצאי", "שבת", "אם", "לא", "עשה", "מעשה", "ומעשה", "בר\"ג", "שנשא", "אשה", "וקרא", "לילה", "הראשונה", "אמרו", "לו", "תלמידיו", "למדתנו", "רבינו", "שחתן", "פטור", "מק\"ש", "אמר", "להם", "איני", "שומע", "לכם", "לבטל", "הימני", "מלכות", "שמים", "אפי'", "שעה", "אחת:"]
def paragraph9 : List String := ["גמ׳", "ת\"ר", "האומנין", "קורין", "בראש", "האילן", "ובראש", "הנדבך", "ומתפללין", "בראש", "הזית", "ובראש", "התאנה", "ושאר", "כל", "האילנות", "יורדים", "למטה", "ומתפללין", "ובעל", "הבית", "בין", "כך", "ובין", "כך", "יורד", "למטה", "ומתפלל", "לפי", "שאין", "דעתו", "מיושבת", "עליו"]

def words : List String := paragraph8 ++ paragraph9
abbrev exemptGroom (groom consummated : Bool) := groom && !consummated
abbrev prayAtop (worker oliveOrFig : Bool) := worker && oliveOrFig

theorem textualCase (c : Bool) :
    ((words.drop 8).take 4 = ["אם", "לא", "עשה", "מעשה"]) ∧
    (exemptGroom true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o : Bool) :
    ((words.drop 47).take 5 = ["ומתפללין", "בראש", "הזית", "ובראש", "התאנה"]) ∧
    (prayAtop true o = o ∧ prayAtop false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.GroomsShemaAndWorkersPrayer
