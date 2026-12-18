import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 11b:5-6. Rabbi Meir gives two hundred in the disputed category where the Sages give one hundred.
MODEL: Aggregate independent contracts in dinars. Fix the category and exclude additions.
-/
namespace Talmud.SettlementAmounts
open Catalog

def test (v : Person) (cases due : Nat) := v=«rabbi-meir» ∧ due=200*cases

def attribution5 : List String := ["מתיב", "רב", "אושעיא", "גדול", "שבא", "על", "הקטנה", "וקטן", "הבא", "על", "הגדולה", "ומוכת", "עץ", "כתובתן", "מאתים", "דברי", "ר\"מ", "וחכמים", "אומרים", "מוכת", "עץ", "כתובתה", "מנה"]
def attribution6 : List String := ["אמר", "רבא", "הכי", "קאמר", "גדול", "הבא", "על", "הקטנה", "ולא", "כלום", "דפחות", "מכאן", "כנותן", "אצבע", "בעין", "דמי", "וקטן", "הבא", "על", "הגדולה", "עשאה", "מוכת", "עץ", "ומוכת", "עץ", "גופא", "פלוגתא", "דר\"מ", "ורבנן"]

def participant (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((attribution5.drop 1).take 2 = ["רב", "אושעיא"]) else
  if p = «rava» then decide ((attribution6.drop 1).take 1 = ["רבא"]) else
  false

theorem premium (c d : Nat) (h : test «rabbi-meir» c d) :
    (participant «rav-hoshaya» = true ∧
     participant «rava» = true) ∧
    (d-100*c=100*c ∧ (d=100*c ↔ c=0)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem collision (c d s : Nat) (h : test «rabbi-meir» c d) :
    (participant «rav-hoshaya» = true ∧
     participant «rava» = true) ∧
    (d=100*s ↔ s=2*c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.SettlementAmounts
