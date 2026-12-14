import VerifiedTalmud.Catalog
/-! 49b:14–16. Grade 3 is superior land, 2 intermediate and 1 inferior. From orphans every claim is collected from inferior land, so the mishna would have had no reason to single out the marriage contract. Damages and debts are collected in the son’s lifetime, so the guarantor pays at their own grade. A marriage contract is collected after death, from orphans, so the guarantor pays it as from orphans, from inferior land, even if from the husband himself it would be intermediate. -/
namespace Talmud.GuarantorForSonAndDaughterInLaw
open Catalog

def paragraph14 : List String := ["אמר", "אביי", "ת\"ש", "הניזקין", "שמין", "להן", "בעידית", "ובעל", "חוב", "בבינונית", "וכתובת", "אשה", "בזיבורית", "ממאן", "אילימא", "מיתמי", "מאי", "איריא", "כתובת", "אשה", "אפילו", "כל", "הני", "נמי", "אלא", "לאו", "מיניה"]
def paragraph15 : List String := ["אמר", "רב", "אחא", "בר", "יעקב", "הכא", "במאי", "עסקינן", "כגון", "שנעשה", "ערב", "לנזקי", "בנו", "לבעל", "חוב", "בנו", "ולכתובת", "כלתו"]
def paragraph16 : List String := ["והאי", "כי", "דיניה", "והאי", "כי", "דיניה", "ניזקין", "ובעל", "חוב", "דמחיים", "גבו", "איהו", "נמי", "כי", "מגבי", "כמחיים", "מגבי", "כתובת", "אשה", "דלאחר", "מיתה", "גביא", "ולאחר", "מיתה", "ממאן", "גביא", "מיתמי", "איהו", "נמי", "כי", "מגבי", "כלאחר", "מיתה", "מגבי"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev landGrade (asFromOrphans : Bool) (ownGrade : Nat) : Nat := if asFromOrphans then 1 else ownGrade

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 27).take 5 = ["אמר", "רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 16).take 8 = ["מאי", "איריא", "כתובת", "אשה", "אפילו", "כל", "הני", "נמי"]) ∧
    (landGrade true 3 = 1 ∧ landGrade true 2 = 1 ∧ landGrade true 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 51).take 5 = ["ניזקין", "ובעל", "חוב", "דמחיים", "גבו"] ∧
     (words.drop 62).take 5 = ["כתובת", "אשה", "דלאחר", "מיתה", "גביא"]) ∧
    (landGrade false 3 = 3 ∧ landGrade false 2 = 2 ∧ landGrade true 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuarantorForSonAndDaughterInLaw
