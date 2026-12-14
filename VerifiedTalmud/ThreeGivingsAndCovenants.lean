import VerifiedTalmud.Catalog
/-! 37b:3–4. Count Sinai, the Tent of Meeting and the plains of Moab. The passage reaches sixteen covenants at each place before this line. Three places give forty-eight. -/
namespace Talmud.ThreeGivingsAndCovenants
open Catalog

def paragraph3 : List String := ["ובפלוגתא", "דהני", "תנאי", "דתניא", "רבי", "ישמעאל", "אומר", "כללות", "נאמרו", "בסיני", "ופרטות", "באהל", "מועד", "ר'", "עקיבא", "אומר", "כללות", "ופרטות", "נאמרו", "בסיני", "ונשנו", "באהל", "מועד", "ונשתלשו", "בערבות", "מואב"]
def paragraph4 : List String := ["ואין", "לך", "כל", "דבר", "מצוה", "ומצוה", "שכתובה", "בתורה", "שלא", "נכרתו", "עליה", "ארבעים", "ושמנה", "בריתות"]

def words : List String := paragraph3 ++ paragraph4


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 4).take 3 = ["רבי", "ישמעאל", "אומר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 14).take 3 = ["עקיבא", "אומר", "כללות"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 18).take 8 = ["נאמרו", "בסיני", "ונשנו", "באהל", "מועד", "ונשתלשו", "בערבות", "מואב"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (places : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 37).take 3 = ["ארבעים", "ושמנה", "בריתות"]) ∧
    (places = 3 → 16 * places = 48) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeGivingsAndCovenants
