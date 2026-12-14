import VerifiedTalmud.Catalog
/-! 55a:5–7. The flag marks property the father actually held. This is the difficulty Ameimar raised, as Huna bar Natan told Rav Ashi. The first flag records the report that the law follows Rav Huna son of Rav Yehoshua; the second, the Gemara’s rejection of it. -/
namespace Talmud.PollTaxAndFirstborn
open Catalog

def paragraph5 : List String := ["אמר", "רב", "אשי", "אמר", "לי", "הונא", "בר", "נתן", "קשי", "בה", "אמימר", "א\"כ", "בטלת", "ירושת", "בנו", "הבכור", "דהוה", "ליה", "ראוי", "ואין", "הבכור", "נוטל", "בראוי", "כבמוחזק"]
def paragraph6 : List String := ["א\"ל", "אי", "הכי", "אפילו", "טסקא", "נמי", "אלא", "מה", "אית", "לך", "למימר", "דיהיב", "טסקא", "ומית", "הכא", "נמי", "דיהיב", "כרגא", "ומית"]
def paragraph7 : List String := ["אמר", "רב", "אשי", "אמר", "לי", "הונא", "בר", "נתן", "שאילתינהו", "לספרי", "דרבא", "ואמרו", "לי", "הלכתא", "כרב", "הונא", "בריה", "דרב", "יהושע", "ולא", "היא", "התם", "לאוקומי", "מילתיה", "הוא", "דאמר"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev firstbornShare (held : Bool) : Nat := if held then 2 else 1
abbrev accepted (reported rejected : Bool) := reported && !rejected

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 9 = ["אמר", "רב", "אשי", "אמר", "לי", "הונא", "בר", "נתן", "קשי"]) else
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 5).take 4 = ["הונא", "בר", "נתן", "קשי"]) else
  if p = «amemar» then decide ((words.drop 8).take 3 = ["קשי", "בה", "אמימר"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 58).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 19).take 5 = ["ואין", "הבכור", "נוטל", "בראוי", "כבמוחזק"]) ∧
    (firstbornShare false = 1 ∧ firstbornShare true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 56).take 8 = ["הלכתא", "כרב", "הונא", "בריה", "דרב", "יהושע", "ולא", "היא"]) ∧
    (accepted s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PollTaxAndFirstborn
