import VerifiedTalmud.Catalog
import VerifiedTalmud.AwnAmongAwns
/-! 119b:25–28. Read Ela here with the parallel of Rabbi Ilaa at 120a:7–8. On the proposed handle account, a hair in a usable group differs from an isolated hair. The alternative protection account remains open. Compare the wording of the two analogies despite the spellings Ela and Ilai. Use the parallel’s separate test for inclusion in the measure. -/
namespace Talmud.FromGroupedAwnsToGroupedHairs
open Catalog

def paragraph25 : List String := ["לישנא", "אחרינא", "אמרי", "לה"]
def paragraph26 : List String := ["הכי", "נמי", "מסתברא", "דמשום", "שומר", "דאי", "סלקא", "דעתך", "משום", "יד", "נימא", "אחת", "למאי", "חזי"]
def paragraph27 : List String := ["כדאמר", "ר'", "אלעא", "במלאי", "שבין", "המלאין", "הכא", "נמי", "בנימא", "שבין", "הנימין"]
def paragraph28 : List String := ["והיכא", "איתמר", "דר'", "אלעאי", "אהא", "דתנן", "המלאי", "שבשבלים", "מיטמאין", "ומטמאין", "ואין", "מצטרפין", "מלאי", "למאי", "חזי", "אמר", "רבי", "אלעאי", "במלאי", "שבין", "המלאים"]

def words : List String := paragraph25 ++ paragraph26 ++ paragraph27 ++ paragraph28
abbrev handle1303 (amongOthers : Bool) := Talmud.AwnAmongAwns.contracts amongOthers false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilaa» then decide ((words.drop 20).take 1 = ["אלעא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 0).take 4 = ["לישנא", "אחרינא", "אמרי", "לה"] ∧
     (words.drop 14).take 4 = ["נימא", "אחת", "למאי", "חזי"] ∧
     (words.drop 24).take 5 = ["הכא", "נמי", "בנימא", "שבין", "הנימין"]) ∧
    (Talmud.AwnAmongAwns.inPassage «rabbi-ilaa» = true ∧ (handle1303 g = true ↔ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 35).take 6 = ["המלאי", "שבשבלים", "מיטמאין", "ומטמאין", "ואין", "מצטרפין"] ∧
     (words.drop 44).take 6 = ["אמר", "רבי", "אלעאי", "במלאי", "שבין", "המלאים"]) ∧
    ((paragraph27.drop 4).take 2 = (Talmud.AwnAmongAwns.paragraph7.drop 8).take 2 ∧ handle1303 true = true ∧ Talmud.AwnAmongAwns.contracts true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromGroupedAwnsToGroupedHairs
