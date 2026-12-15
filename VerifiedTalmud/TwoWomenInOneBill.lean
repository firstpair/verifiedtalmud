import VerifiedTalmud.Catalog
/-! 87a:6–7. The flags mark two women divorced by one bill and a separate clause for each. Without separate clauses two women are divorced by one bill, which the Torah excludes. Same flags. He went back and wrote a separate clause for each couple. -/
namespace Talmud.TwoWomenInOneBill
open Catalog

def paragraph6 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "לריש", "לקיש", "דאמר", "זמן", "אחד", "לכולן", "נמי", "טופס", "הוי", "והיכי", "דמי", "כלל", "דכתיב", "ביה", "הכי", "אנו", "פלוני", "ופלוני", "גירשנו", "נשותינו", "פלונית", "ופלונית", "נמצאו", "שתי", "נשים", "מתגרשות", "בגט", "אחד", "והתורה", "אמרה", "וכתב", "לה", "ולא", "לה", "ולחברתה"]
def paragraph7 : List String := ["דהדר", "כתב", "פלוני", "גירש", "פלונית", "ופלוני", "גירש", "פלונית"]

def words : List String := paragraph6 ++ paragraph7
abbrev validBill (twoWomenOneBill separateClauses : Bool) : Bool := !twoWomenOneBill || separateClauses

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 1 = ["אשי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 1 = ["לקיש"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 6 = ["נמצאו", "שתי", "נשים", "מתגרשות", "בגט", "אחד"]) ∧
    (validBill true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 39).take 5 = ["דהדר", "כתב", "פלוני", "גירש", "פלונית"]) ∧
    (validBill t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoWomenInOneBill
