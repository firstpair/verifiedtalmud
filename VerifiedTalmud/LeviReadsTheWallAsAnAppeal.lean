import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10b:4. The antecedent at 10b:2 and aligned translation identify Hezekiah as the speaker and Solomon as the ancestor. Compare the woman of Shunem and her son with the builder of the sanctuary and his descendant. Assume the revival of the son as precedent. To make the appeal on behalf of a descendant, the reasoning also transfers the benefit across generations. This models the plea without asserting it guarantees recovery. -/
namespace Talmud.LeviReadsTheWallAsAnAppeal
open Catalog

def words : List String := ["ר'", "לוי", "אמר", "על", "עסקי", "הקיר", "אמר", "לפניו", "רבונו", "של", "עולם", "ומה", "שונמית", "שלא", "עשתה", "אלא", "קיר", "אחת", "קטנה", "החיית", "את", "בנה", "אבי", "אבא", "שחפה", "את", "ההיכל", "כולו", "בכסף", "ובזהב", "על", "אחת", "כמה", "וכמה", "(ישעיהו", "לח,", "ג)", "זכר", "נא", "את", "אשר", "התהלכתי", "לפניך", "באמת", "ובלב", "שלם", "והטוב", "בעיניך", "עשיתי"]

abbrev appeal1475 (precedent greater inherited : Bool) := precedent && greater && inherited
abbrev parallel1475 := [(«shunamites»,«son-of-the-shunammite»),(«king-solomon»,«hezekiah»)]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 0).take 2 = ["ר'", "לוי"]) else
  if p = «hezekiah» then decide ((words.drop 6).take 2 = ["אמר", "לפניו"]) else
  if p = «shunamites» then decide ((words.drop 12).take 1 = ["שונמית"]) else
  if p = «son-of-the-shunammite» then decide ((words.drop 21).take 1 = ["בנה"]) else
  if p = «king-solomon» then decide ((words.drop 22).take 2 = ["אבי", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-levi» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «shunamites» = true ∧
     inPassage «son-of-the-shunammite» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 11).take 11 = ["ומה", "שונמית", "שלא", "עשתה", "אלא", "קיר", "אחת", "קטנה", "החיית", "את", "בנה"] ∧
     (words.drop 22).take 8 = ["אבי", "אבא", "שחפה", "את", "ההיכל", "כולו", "בכסף", "ובזהב"]) ∧
    ((parallel1475.map Prod.fst).Nodup ∧ (parallel1475.map Prod.snd).Nodup ∧ parallel1475.lookup «king-solomon» = some «hezekiah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g i : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «shunamites» = true ∧
     inPassage «son-of-the-shunammite» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 30).take 4 = ["על", "אחת", "כמה", "וכמה"] ∧
     (words.drop 37).take 9 = ["זכר", "נא", "את", "אשר", "התהלכתי", "לפניך", "באמת", "ובלב", "שלם"]) ∧
    (appeal1475 true g i ≠ g ↔ g = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases i <;> decide

end Talmud.LeviReadsTheWallAsAnAppeal
