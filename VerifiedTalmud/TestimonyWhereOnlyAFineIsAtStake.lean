import VerifiedTalmud.Catalog
/-! 33a:20. Restrict to the fine in the daughter’s case. The admitted claim alone has no independent compensatory payment. With no admission, testimony suffices regardless of the view concerning later evidence. The following explanation limits exemption on confession to cases without witnesses. Compare that reading with one where confession defeats recovery even in the presence of evidence. -/
namespace Talmud.TestimonyWhereOnlyAFineIsAtStake
open Catalog

def words : List String := ["ת\"ש", "משביע", "אני", "עליכם", "אם", "לא", "תבואו", "ותעידוני"]
def context33bp1 : List String := ["שהוציא", "איש", "פלוני", "שם", "רע", "על", "בתי", "חייבין", "הודה", "מפי", "עצמו", "פטור"]
def context33bp2 : List String := ["הא", "מני", "ר'", "אלעזר", "בר'", "שמעון", "היא", "דאמר", "יבואו", "עדים", "ויעידו"]
def context33bp4 : List String := ["כולה", "ר'", "אלעזר", "בר'", "שמעון", "היא", "וה\"ק", "לא", "משכחת", "לה", "הודה", "מפי", "עצמו", "דפטור", "אלא", "היכא", "דליכא", "עדים", "כלל", "והודה", "מעצמו:"]


def recoverable (testimony confession survives : Bool) := testimony && (!confession || survives)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((context33bp2.drop 3).take 3 = ["אלעזר", "בר'", "שמעון"]) else
  false

theorem noIndependentPayment (s : Bool) :
    ((context33bp1.drop 0).take 8 = ["שהוציא", "איש", "פלוני", "שם", "רע", "על", "בתי", "חייבין"] ∧
     (context33bp1.drop 8).take 4 = ["הודה", "מפי", "עצמו", "פטור"] ∧
     (words.drop 1).take 7 = ["משביע", "אני", "עליכם", "אם", "לא", "תבואו", "ותעידוני"]) ∧
    (recoverable false true s = false ∧ recoverable true false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem admissionAndEvidence (t c : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (context33bp1.drop 0).take 8 = ["שהוציא", "איש", "פלוני", "שם", "רע", "על", "בתי", "חייבין"] ∧
     (context33bp1.drop 8).take 4 = ["הודה", "מפי", "עצמו", "פטור"] ∧
     (context33bp4.drop 14).take 7 = ["אלא", "היכא", "דליכא", "עדים", "כלל", "והודה", "מעצמו:"] ∧
     (words.drop 0).take 4 = ["ת\"ש", "משביע", "אני", "עליכם"]) ∧
    (recoverable t c true ≠ recoverable t c false ↔ t = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

end Talmud.TestimonyWhereOnlyAFineIsAtStake
