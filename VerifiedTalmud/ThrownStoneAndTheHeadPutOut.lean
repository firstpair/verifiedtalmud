import VerifiedTalmud.Catalog
/-! 8a:4. The first flag marks that the victim put his head out after the stone was thrown, the second Rabbi Eliezer ben Ya’akov’s view. Without the late head, he is exiled. The Sage is written ר״א בן יעקב, an abbreviation, and the catalog has two entries for that name, so he is not named. The flags are as before. On his view the thrower is exempt. -/
namespace Talmud.ThrownStoneAndTheHeadPutOut
open Catalog

def words : List String := ["מתני׳", "הזורק", "אבן", "לרה\"ר", "והרג", "ה\"ז", "גולה", "ר\"א", "בן", "יעקב", "אומר", "אם", "מכשיצאתה", "האבן", "מידו", "הוציא", "הלה", "את", "ראשו", "וקבלה", "ה\"ז", "פטור"]

abbrev exiled (headOutAfter eliezerView : Bool) := !(headOutAfter && eliezerView)

theorem textualCase (v : Bool) :
    ((words.drop 1).take 2 = ["הזורק", "אבן"]) ∧
    (exiled false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    ((words.drop 15).take 5 = ["הוציא", "הלה", "את", "ראשו", "וקבלה"]) ∧
    (exiled true v = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ThrownStoneAndTheHeadPutOut
