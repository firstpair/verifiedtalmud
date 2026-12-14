import VerifiedTalmud.Catalog
/-! 2a:5–6. The mitzvot Israel performs come and testify for them; the flags mark Israel and performance. The idol makers’ witnesses are their idols, which do not profit them; the first flag marks idols as the witnesses. -/
namespace Talmud.MitzvotAsWitnessesAndIdolsAsWitnesses
open Catalog

def paragraph5 : List String := ["והאי", "יתנו", "עידיהם", "ויצדקו", "בעובדי", "כוכבים", "כתיב", "הא", "בישראל", "כתיב", "דאמר", "ריב\"ל", "כל", "מצות", "שישראל", "עושין", "בעולם", "הזה", "באות", "ומעידות", "להם", "לעוה\"ב", "שנאמר", "יתנו", "עידיהם", "ויצדקו", "אלו", "ישראל", "ישמעו", "ויאמרו", "אמת", "אלו", "עובדי", "כוכבים"]
def paragraph6 : List String := ["אלא", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "מאן", "דאמר", "עידיהן", "מהכא", "(ישעיהו", "מד,", "ט)", "יוצרי", "פסל", "כולם", "תוהו", "וחמודיהם", "בל", "יועילו", "ועידיהם", "המה"]

def words : List String := paragraph5 ++ paragraph6
abbrev testifiesFor (israel performed : Bool) := israel && performed
abbrev profits (idols witnesses : Bool) := !idols && witnesses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 11).take 3 = ["ריב\"ל", "כל", "מצות"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 37).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 12).take 8 = ["כל", "מצות", "שישראל", "עושין", "בעולם", "הזה", "באות", "ומעידות"]) ∧
    (testifiesFor true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 48).take 4 = ["יוצרי", "פסל", "כולם", "תוהו"]) ∧
    (profits true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MitzvotAsWitnessesAndIdolsAsWitnesses
