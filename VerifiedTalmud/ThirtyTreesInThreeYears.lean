import VerifiedTalmud.Catalog
/-! 37a:1, 37a:2. Abaye reasons from Rabbi Yishmael. At ten trees per beit sea, three disjoint annual groups of ten account for all thirty trees on three beit sea. Fix the rotation and mark whether other fruit was left unharvested. Whole-field possession needs dispersion and no neglected yield. A local claim is left open. -/
namespace Talmud.ThirtyTreesInThreeYears
open Catalog

def paragraph1 : List String := ["לאו", "מי", "אמר", "ר'", "ישמעאל", "חד", "פירא", "הוי", "חזקה", "לכולהו", "פירי", "הכא", "נמי", "הני", "הוו", "חזקה", "להני", "והני", "הוו", "חזקה", "להני"]
def paragraph2 : List String := ["והני", "מילי", "היכא", "דלא", "אפיקו", "אבל", "אפיקו", "ולא", "אכל", "לא", "הויא", "חזקה", "והוא", "דבאזי", "באזוזי:"]
def context36bp8 : List String := ["אמר", "רבי", "ישמעאל", "בד\"א", "בשדה", "הלבן:", "אמר", "אביי", "מדרבי", "ישמעאל", "נשמע", "לרבנן", "היו", "לו", "שלשים", "אילנות", "ממטע", "עשרה", "לבית", "סאה", "אכל", "עשרה", "בשנה", "זו", "ועשרה", "בשנה", "זו", "ועשרה", "בשנה", "זו", "הרי", "זו", "חזקה"]
def words : List String := paragraph1 ++ paragraph2

def whole (dispersed neglected : Bool) := dispersed && !neglected

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context36bp8.drop 6).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem rotation (per total : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 6 = ["חד", "פירא", "הוי", "חזקה", "לכולהו", "פירי"] ∧
     (words.drop 13).take 4 = ["הני", "הוו", "חזקה", "להני"]) ∧
    (per = 10 → total = 30 → 3*per = total ∧ total / per = 3) := by
  refine ⟨by decide, ?_⟩
  rintro rfl rfl
  decide

theorem distribution (spread skipped : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 26).take 10 = ["אבל", "אפיקו", "ולא", "אכל", "לא", "הויא", "חזקה", "והוא", "דבאזי", "באזוזי:"]) ∧
    ((whole spread skipped = true ↔ spread = true ∧ skipped = false)) := by
  refine ⟨by decide, ?_⟩
  cases spread <;> cases skipped <;> decide

end Talmud.ThirtyTreesInThreeYears
