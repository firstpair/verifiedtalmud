import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 33a:1. The same unprefixed verb occurs three times in a run of clauses. The gap from one occurrence to the next is exactly four words both times. The first name in the central chain echoes the end of the preceding citation. Then the final noun of each of the first two clauses becomes the second word of the next. -/
namespace Talmud.AmosAndIsaiahFrameTheRepeatedSequence
open Catalog

def words : List String := ["דאכלן", "ולא", "עבדן", "וכתיב", "(עמוס", "ד,", "ט)", "הכיתי", "אתכם", "בשדפון", "ובירקון", "הרבות", "גנותיכם", "וכרמיכם", "ותאניכם", "וזיתיכם", "יאכל", "הגזם", "וכתיב", "(יואל", "א,", "ד)", "יתר", "הגזם", "אכל", "הארבה", "ויתר", "הארבה", "אכל", "הילק", "ויתר", "הילק", "אכל", "החסיל", "וכתי'", "(ישעיהו", "ט,", "יט)", "ויגזור", "על", "ימין", "ורעב", "ויאכל", "על", "שמאל", "ולא", "שבעו", "איש", "בשר", "זרועו", "יאכלו", "אל", "תקרי", "בשר", "זרועו", "אלא", "בשר", "זרעו:"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 24).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «amos» then decide ((words.drop 4).take 1 = ["(עמוס"]) else
  if p = «isaiah» then decide ((words.drop 35).take 1 = ["(ישעיהו"]) else
  false


def participant (p : Person) : Bool :=
  if p = «yoel» then decide ((words.drop 19).take 3 = ["(יואל", "א,", "ד)"]) else
  false

theorem textualCase  :
    (participant «yoel» = true) ∧
    ((inPassage «amos» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 22).take 4 = ["יתר", "הגזם", "אכל", "הארבה"] ∧
     (words.drop 26).take 4 = ["ויתר", "הארבה", "אכל", "הילק"] ∧
     (words.drop 30).take 4 = ["ויתר", "הילק", "אכל", "החסיל"]) ∧
    (let i := 22 + 2; hits = [i,i+4,i+8] ∧ 4 < i ∧ i+8 < 35)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «yoel» = true) ∧
    ((inPassage «amos» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 16).take 2 = ["יאכל", "הגזם"] ∧
     (words.drop 22).take 4 = ["יתר", "הגזם", "אכל", "הארבה"] ∧
     (words.drop 26).take 4 = ["ויתר", "הארבה", "אכל", "הילק"] ∧
     (words.drop 30).take 4 = ["ויתר", "הילק", "אכל", "החסיל"]) ∧
    (let a := (words.drop 22).take 4; let b := (words.drop 26).take 4; let c := (words.drop 30).take 4; ((words.drop 16).take 2).getLast? = a[1]? ∧ a.getLast? = b[1]? ∧ b.getLast? = c[1]?)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmosAndIsaiahFrameTheRepeatedSequence
