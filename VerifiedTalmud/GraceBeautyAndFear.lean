import VerifiedTalmud.Catalog
/-! 20a:3–4. Number the clauses grace, beauty and fear of the Lord from zero. Use the same numbering of the clauses. -/
namespace Talmud.GraceBeautyAndFear
open Catalog

def paragraph3 : List String := ["אמר", "רבי", "שמואל", "בר", "נחמן", "אמר", "רבי", "יונתן", "מאי", "דכתיב", "(משלי", "לא,", "ל)", "שקר", "החן", "והבל", "היופי", "שקר", "החן", "זה", "יוסף", "והבל", "היופי", "זה", "בועז", "יראת", "ה'", "היא", "תתהלל", "זה", "פלטי", "בן", "ליש"]
def paragraph4 : List String := ["דבר", "אחר", "שקר", "החן", "זה", "דורו", "של", "משה", "והבל", "היופי", "זה", "דורו", "של", "יהושע", "יראת", "ה'", "היא", "תתהלל", "זה", "דורו", "של", "חזקיה"]

def words : List String := paragraph3 ++ paragraph4
abbrev clause (k : Nat) : Person := if k = 0 then «joseph» else if k = 1 then «boaz» else «palti-the-son-of-laish»
abbrev generation (k : Nat) : Person := if k = 0 then «moses» else if k = 1 then «joshua» else «hezekiah»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 2).take 3 = ["שמואל", "בר", "נחמן"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 7).take 1 = ["יונתן"]) else
  if p = «joseph» then decide ((words.drop 20).take 1 = ["יוסף"]) else
  if p = «boaz» then decide ((words.drop 24).take 1 = ["בועז"]) else
  if p = «palti-the-son-of-laish» then decide ((words.drop 30).take 3 = ["פלטי", "בן", "ליש"]) else
  if p = «moses» then decide ((words.drop 40).take 1 = ["משה"]) else
  if p = «joshua» then decide ((words.drop 46).take 1 = ["יהושע"]) else
  if p = «hezekiah» then decide ((words.drop 54).take 1 = ["חזקיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «joseph» = true ∧
     inPassage «boaz» = true ∧
     inPassage «palti-the-son-of-laish» = true ∧
     inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 29).take 4 = ["זה", "פלטי", "בן", "ליש"]) ∧
    (clause 0 = «joseph» ∧ clause 1 = «boaz» ∧ clause 2 = «palti-the-son-of-laish») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «joseph» = true ∧
     inPassage «boaz» = true ∧
     inPassage «palti-the-son-of-laish» = true ∧
     inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 51).take 4 = ["זה", "דורו", "של", "חזקיה"]) ∧
    (generation 0 = «moses» ∧ generation 1 = «joshua» ∧ generation 2 = «hezekiah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GraceBeautyAndFear
