import VerifiedTalmud.Catalog
/-! 63a:7–9. The flags mark an ornament, a weapon, and Rabbi Eliezer’s view. Chains are neither, so she may not. Rabbi Eliezer (ben Hyrcanus) says weapons are ornaments for him; the Rabbis disagree. Abaye compares unneeded weapons in the messianic era to a lamp at noon. -/
namespace Talmud.WeaponsAsOrnaments
open Catalog

def paragraph7 : List String := ["כבלים", "טמאים", "ואין", "יוצאין", "בהן", "בשבת:"]
def paragraph8 : List String := ["גמ׳", "מאי", "באלה", "קולפא:"]
def paragraph9 : List String := ["ר'", "אליעזר", "אומר", "תכשיטין", "הן", "לו:", "תניא", "אמרו", "לו", "לרבי", "אליעזר", "וכי", "מאחר", "דתכשיטין", "הן", "לו", "מפני", "מה", "הן", "בטלין", "לימות", "המשיח", "אמר", "להן", "לפי", "שאינן", "צריכין", "שנאמר", "(ישעיהו", "ב,", "ד)", "לא", "ישא", "גוי", "אל", "גוי", "חרב", "ותהוי", "לנוי", "בעלמא", "אמר", "אביי", "מידי", "דהוה", "אשרגא", "בטיהרא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev goesOut (ornament weapon eliezerView : Bool) : Bool := ornament || (weapon && eliezerView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 3 = ["ר'", "אליעזר", "אומר"]) else
  if p = «abaye» then decide ((words.drop 50).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["כבלים", "טמאים", "ואין", "יוצאין", "בהן"]) ∧
    (goesOut false false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 12).take 3 = ["אומר", "תכשיטין", "הן"]) ∧
    (goesOut false true true = true ∧ goesOut false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WeaponsAsOrnaments
