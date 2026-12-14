import VerifiedTalmud.Catalog
/-! 168a:9–10. Each side selects one judge. The second view writes one document for each party. -/
namespace Talmud.ArbitrationDocuments
open Catalog

def paragraph9 : List String := ["אין", "כותבין", "שטרי", "בירורין", "אלא", "מדעת", "שניהם", "וכו':", "מאי", "שטרי", "בירורין", "הכא", "תרגימו", "שטרי", "טענתא", "רב", "ירמיה", "בר", "אבא", "אמר", "זה", "בורר", "לו", "אחד", "וזה", "בורר", "לו", "אחד:"]
def paragraph10 : List String := ["ר\"ש", "בן", "גמליאל", "אומר", "לשניהם", "כותבין", "שנים", "לזה", "בעצמו", "ולזה", "בעצמו:", "לימא", "בכופין", "על", "מדת", "סדום", "קא", "מיפלגי"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 16).take 3 = ["ירמיה", "בר", "אבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 20).take 8 = ["זה", "בורר", "לו", "אחד", "וזה", "בורר", "לו", "אחד:"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (shared each : Nat) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 32).take 7 = ["לשניהם", "כותבין", "שנים", "לזה", "בעצמו", "ולזה", "בעצמו:"]) ∧
    (shared = 1 → each = 2 → each - shared = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ArbitrationDocuments
