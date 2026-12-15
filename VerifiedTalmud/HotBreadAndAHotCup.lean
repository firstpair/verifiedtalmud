import VerifiedTalmud.Catalog
/-! 24a:9. Even when the other objects, these too are vows of exhortation. Rabbi Eliezer ben Ya’akov is left unnamed: the catalog has identical (i)/(ii) entries. The first flag is that the host insists; the second that the guest objects. The Rabbis did not concede where the guest objected, since his objection shows the vow was meant seriously. The first flag is that the guest objected; the second that the vow was for the host’s honour. -/
namespace Talmud.HotBreadAndAHotCup
open Catalog

def words : List String := ["תא", "שמע", "יתר", "על", "כן", "אמר", "רבי", "אליעזר", "בן", "יעקב", "האומר", "לחבירו", "קונם", "שאני", "נהנה", "לך", "אם", "אי", "אתה", "מתארח", "אצלי", "ותאכל", "עמי", "פת", "חמה", "ותשתה", "עמי", "כוס", "חמין", "והלה", "הקפיד", "כנגדו", "אף", "אלו", "נדרי", "זירוזין", "ולא", "הודו", "לו", "חכמים", "מאי", "לא", "הודו", "לו", "חכמים", "לאו"]

abbrev exhortationVow (hostInsists guestObjects : Bool) : Bool := hostInsists && guestObjects
abbrev sagesAgree (guestObjects forHostsHonour : Bool) : Bool := !guestObjects && forHostsHonour

theorem textualCase (g : Bool) :
    ((words.drop 32).take 4 = ["אף", "אלו", "נדרי", "זירוזין"]) ∧
    (exhortationVow true true = true ∧ exhortationVow false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (h : Bool) :
    ((words.drop 36).take 4 = ["ולא", "הודו", "לו", "חכמים"]) ∧
    (sagesAgree true h = false ∧ sagesAgree false true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HotBreadAndAHotCup
