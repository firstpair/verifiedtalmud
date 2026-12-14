import VerifiedTalmud.Catalog
/-! 106a:4–5. Severity codes: carcass meat 1, pig meat 2, divorce 3, killing 4. Rav Naḥman bar Yitzḥak gives a mnemonic for the versions of Rav Dimi and Ravin. He takes the graver one from each pair: pig meat over carcass meat, killing over divorce. -/
namespace Talmud.FirstAndFinalWatersVersions
open Catalog

def paragraph4 : List String := ["כי", "אתא", "רבין", "אמר", "ראשונים", "האכילו", "בשר", "נבלה", "אחרונים", "הרגו", "את", "הנפש", "אמר", "רב", "נחמן", "בר", "יצחק", "וסימניך", "אתא", "רב", "דימי", "אפקה", "אתא", "רבין", "קטלה"]
def paragraph5 : List String := ["ר'", "אבא", "מתני", "חדא", "מהני", "וחדא", "מהני", "לחומרא"]

def words : List String := paragraph4 ++ paragraph5
abbrev harm (finalWaters : Bool) (first final : Nat) : Nat := if finalWaters then final else first
abbrev stricter (a b : Nat) : Nat := max a b

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 2).take 1 = ["רבין"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 13).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-dimi» then decide ((words.drop 19).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-abba» then decide ((words.drop 26).take 1 = ["אבא"]) else
  false

theorem textualCase  :
    (inPassage «ravin» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 4).take 8 = ["ראשונים", "האכילו", "בשר", "נבלה", "אחרונים", "הרגו", "את", "הנפש"]) ∧
    (harm false 1 4 = 1 ∧ harm true 1 4 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravin» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 28).take 5 = ["חדא", "מהני", "וחדא", "מהני", "לחומרא"]) ∧
    (stricter 2 1 = 2 ∧ stricter 3 4 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstAndFinalWatersVersions
