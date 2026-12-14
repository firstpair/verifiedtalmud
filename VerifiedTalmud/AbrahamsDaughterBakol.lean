import VerifiedTalmud.Catalog
/-! 141a:5–6. The function records each tanna’s reading of the verse: Rabbi Meir says he had none, Rabbi Yehuda that he had one. The first flag is what he said, that Abraham lacked not even a daughter. The Gemara requires the second statement, which he did not make. -/
namespace Talmud.AbrahamsDaughterBakol
open Catalog

def paragraph5 : List String := ["ואיבעית", "אימא", "הא", "מני", "ר'", "יהודה", "היא"]
def paragraph6 : List String := ["הי", "רבי", "יהודה", "אילימא", "רבי", "יהודה", "דבכל", "דתניא", "(בראשית", "כד,", "א)", "וה'", "ברך", "את", "אברהם", "בכל", "רבי", "מאיר", "אומר", "שלא", "היה", "לו", "בת", "רבי", "יהודה", "אומר", "שהיתה", "לו", "בת", "ובכל", "שמה", "אימור", "דשמעת", "ליה", "לרבי", "יהודה", "ברתא", "נמי", "לא", "חסריה", "רחמנא", "לאברהם", "דעדיפא", "מבן", "מי", "שמעת", "ליה"]

def words : List String := paragraph5 ++ paragraph6
def hadDaughter (p : Person) : Bool := decide (p = «rabbi-yehudah-b-ilai»)
abbrev provesPreference (notLacking saidBetterThanSon : Bool) := saidBetterThanSon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabbi-meir» then decide ((words.drop 23).take 2 = ["רבי", "מאיר"]) else
  if p = «abraham» then decide ((words.drop 21).take 1 = ["אברהם"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 0).take 4 = ["ואיבעית", "אימא", "הא", "מני"]) ∧
    (hadDaughter «rabbi-meir» = false ∧ hadDaughter «rabbi-yehudah-b-ilai» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 49).take 5 = ["דעדיפא", "מבן", "מי", "שמעת", "ליה"]) ∧
    (provesPreference true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AbrahamsDaughterBakol
