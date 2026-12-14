import VerifiedTalmud.Catalog
/-! 88a:4–6. The first flag selects Rabbi Yehuda’s view, the second says other blood is there. He requires it only when no other blood is there. The first flag selects his view, the second says the blood of the soul was already covered. Once that is covered, the rest is exempt. -/
namespace Talmud.CoveringSpurtedBloodAndTheRest
open Catalog

def paragraph4 : List String := ["דם", "הניתז", "ושעל", "הסכין", "[וכו']:", "תנו", "רבנן", "וכסהו", "מלמד", "שדם", "הניתז", "ושעל", "הסכין", "חייב", "לכסות", "אמר", "רבי", "יהודה", "אימתי", "בזמן", "שאין", "שם", "דם", "אלא", "הוא", "אבל", "יש", "שם", "דם", "שלא", "הוא", "פטור", "מלכסות"]
def paragraph5 : List String := ["תניא", "אידך", "וכסהו", "מלמד", "שכל", "דמו", "חייב", "לכסות", "מכאן", "אמרו", "דם", "הניתז", "ושעל", "אגפיים", "חייב", "לכסות", "אמר", "רבן", "שמעון", "בן", "גמליאל", "במה", "דברים", "אמורים", "שלא", "כסה", "דם", "הנפש", "אבל", "כסה", "דם", "הנפש", "פטור", "מלכסות"]
def paragraph6 : List String := ["במאי", "קא", "מיפלגי", "רבנן", "סברי", "דמו", "כל", "דמו", "ר'", "יהודה", "סבר", "דמו", "ואפילו", "מקצת", "דמו", "ורשב\"ג", "סבר", "דמו", "המיוחד:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mustCoverSpurt (yehudaView otherBlood : Bool) := !(yehudaView && otherBlood)
abbrev mustCoverRest (rsbgView coveredSoulBlood : Bool) := !(rsbgView && coveredSoulBlood)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 4 = ["אמר", "רבי", "יהודה", "אימתי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 49).take 6 = ["אמר", "רבן", "שמעון", "בן", "גמליאל", "במה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 19).take 6 = ["בזמן", "שאין", "שם", "דם", "אלא", "הוא"]) ∧
    (mustCoverSpurt true o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 57).take 10 = ["שלא", "כסה", "דם", "הנפש", "אבל", "כסה", "דם", "הנפש", "פטור", "מלכסות"]) ∧
    (mustCoverRest true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CoveringSpurtedBloodAndTheRest
