import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 21b:10-13. Shmuel explains the first ruling by reserving the essential text. Rabbi Yehuda requires detached writing and signing.
MODEL: Compare after-the-fact cases where signatures occur after detachment and all other conditions hold.
-/
namespace Talmud.DetachedEssentials
open Catalog

def test (v : Person) (form essentials : Prop) := essentials ∧ (v=«shmuel-(amora)» ∨ form)

def attribution11 : List String := ["ר'", "יהודה", "בן", "בתירא", "אומר", "אין", "כותבין", "לא", "על", "הנייר", "המחוק", "ולא", "על", "הדיפתרא", "מפני", "שהוא", "יכול", "להזדייף", "וחכמים", "מכשירין:"]
def attribution12 : List String := ["גמ׳", "כתבו", "על", "המחובר", "והאמרת", "רישא", "אין", "כותבין", "אמר", "רב", "יהודה", "אמר", "שמואל", "והוא", "ששייר", "מקום", "התורף"]
def attribution13 : List String := ["וכן", "אמר", "ר'", "אלעזר", "א\"ר", "אושעיא", "והוא", "ששייר", "מקום", "התורף", "וכן", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "והוא", "ששייר", "מקום", "התורף", "ור'", "אלעזר", "היא", "דאמר", "עדי", "מסירה", "כרתי"]

def participant (p : Person) : Bool :=
  if p = «yehuda-ben-beteira-unspecified» then decide ((attribution11.drop 0).take 4 = ["ר'", "יהודה", "בן", "בתירא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution12.drop 9).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution13.drop 2).take 2 = ["ר'", "אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((attribution13.drop 4).take 2 = ["א\"ר", "אושעיא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution13.drop 12).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution13.drop 16).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem boundary (f e : Prop) :
    (participant «yehuda-ben-beteira-unspecified» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((test «shmuel-(amora)» f e ∧ ¬test «rabbi-yehudah-b-ilai» f e) ↔ ¬f ∧ e) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem failure (f e : Prop) (h : ¬test «shmuel-(amora)» f e) :
    (participant «yehuda-ben-beteira-unspecified» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬test «rabbi-yehudah-b-ilai» f e ∧ ¬test «shmuel-(amora)» True e) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.DetachedEssentials
