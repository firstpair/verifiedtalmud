import VerifiedTalmud.Catalog
/-! 79a:11. The first flag marks produce attached to the ground, the second the moment she enters the marriage (otherwise her exit). Where his right is strong on entry it is weak on exit. Rabbi Shimon of the mishna is taken to be Rabbi Shimon bar Yoḥai, the project’s convention for ר"ש in a Mishnah. Attached produce is his when she enters and hers when she leaves. -/
namespace Talmud.AttachedAtEntryHisAtExitHers
open Catalog

def words : List String := ["ר\"ש", "אומר", "מקום", "שיפה", "כחו", "בכניסתה", "הורע", "כחו", "ביציאתה", "מקום", "שהורע", "כחו", "בכניסתה", "יפה", "כחו", "ביציאתה", "כיצד", "פירות", "המחוברים", "לקרקע", "בכניסתה", "שלו", "וביציאתה", "שלה", "והתלושין", "מן", "הקרקע", "בכניסתה", "שלה", "וביציאתה", "שלו:"]

abbrev husbandsFruit (attached atEntry : Bool) : Bool := attached == atEntry

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 7 = ["מקום", "שיפה", "כחו", "בכניסתה", "הורע", "כחו", "ביציאתה"]) ∧
    (husbandsFruit a a = true ∧ husbandsFruit a (!a) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 7 = ["פירות", "המחוברים", "לקרקע", "בכניסתה", "שלו", "וביציאתה", "שלה"]) ∧
    (husbandsFruit true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AttachedAtEntryHisAtExitHers
