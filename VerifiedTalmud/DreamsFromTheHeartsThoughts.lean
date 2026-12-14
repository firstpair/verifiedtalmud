import VerifiedTalmud.Catalog
/-! 55b:21. The first flag marks a thought of the waking heart, the second a thing no one imagines. Rabbi Shmuel bar Naḥmani reports the rule from Rabbi Yonatan, taken here as Rabbi Yonatan ben Elazar, his regular teacher. A golden palm and an elephant passing through the eye of a needle are never imagined, so they are never shown. -/
namespace Talmud.DreamsFromTheHeartsThoughts
open Catalog

def words : List String := ["אמר", "ר'", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "אין", "מראין", "לו", "לאדם", "אלא", "מהרהורי", "לבו", "שנאמר", "(דניאל", "ב,", "כט)", "אנת", "מלכא", "רעיונך", "על", "משכבך", "סליקו", "ואיבעית", "אימא", "מהכא", "(דניאל", "ב,", "ל)", "ורעיוני", "לבבך", "תנדע", "אמר", "רבא", "תדע", "דלא", "מחוו", "ליה", "לאינש", "לא", "דקלא", "דדהבא", "ולא", "פילא", "דעייל", "בקופא", "דמחטא:"]

abbrev shown (thought neverImagined : Bool) := thought && !neverImagined

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 2).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan-b-elazar» then decide ((words.drop 6).take 3 = ["יונתן", "אין", "מראין"]) else
  if p = «rava» then decide ((words.drop 33).take 3 = ["אמר", "רבא", "תדע"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 7 = ["אין", "מראין", "לו", "לאדם", "אלא", "מהרהורי", "לבו"]) ∧
    (shown false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 8 = ["לא", "דקלא", "דדהבא", "ולא", "פילא", "דעייל", "בקופא", "דמחטא:"]) ∧
    (shown t true = false ∧ (shown t false = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.DreamsFromTheHeartsThoughts
