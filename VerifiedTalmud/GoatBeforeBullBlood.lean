import VerifiedTalmud.Catalog
/-! 61a:2. Code renewed slaughter as two and renewed sprinkling as one. The first flag marks slaughter before the bull’s inner gifts, the second that the error concerns the gifts in the Sanctuary. The mishna speaks of the gifts in the Sanctuary, made after the inner gifts were complete, so only sprinkling is repeated. Rabbi Afes said the same. -/
namespace Talmud.GoatBeforeBullBlood
open Catalog

def words : List String := ["אמר", "עולא", "שעיר", "ששחטו", "קודם", "מתן", "דמו", "של", "פר", "לא", "עשה", "ולא", "כלום", "תנן", "הקדים", "דם", "השעיר", "לדם", "הפר", "יחזור", "ויזה", "מדם", "השעיר", "אחר", "דם", "הפר", "ואם", "איתא", "יחזור", "וישחוט", "מבעי", "ליה", "תרגמא", "עולא", "במתנות", "שבהיכל", "וכן", "אמר", "ר'", "אפס", "במתנות", "שבהיכל"]

abbrev redo (beforeBullInner sanctuaryGifts : Bool) : Nat := if beforeBullInner && !sanctuaryGifts then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 3 = ["אמר", "עולא", "שעיר"]) else
  if p = «rabbi-aphes» then decide ((words.drop 36).take 4 = ["וכן", "אמר", "ר'", "אפס"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-aphes» = true ∧
     (words.drop 2).take 11 = ["שעיר", "ששחטו", "קודם", "מתן", "דמו", "של", "פר", "לא", "עשה", "ולא", "כלום"]) ∧
    (redo true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-aphes» = true ∧
     (words.drop 32).take 4 = ["תרגמא", "עולא", "במתנות", "שבהיכל"]) ∧
    (redo b true = 1) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GoatBeforeBullBlood
