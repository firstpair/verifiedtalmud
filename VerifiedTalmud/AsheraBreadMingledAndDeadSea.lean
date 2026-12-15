import VerifiedTalmud.Catalog
/-! 49b:1–2. The first flag says the oven is new, the second that it was fired with ashera wood. A new oven is hardened by the forbidden fire and must be shattered; an old one need only cool. The first flag says the forbidden loaf was mixed with others, the second that the ruling follows Rabbi Eliezer, who lets one cast the value of the benefit into the Dead Sea. The Rabbis answer that idolatry has no redemption. ר"א of this Mishnah is taken as Rabbi Eliezer (ben Hyrcanus), as the parallel Mishnah reads and the English gives. -/
namespace Talmud.AsheraBreadMingledAndDeadSea
open Catalog

def paragraph1 : List String := ["מתני׳", "נטל", "ממנה", "עצים", "אסורין", "בהנאה", "הסיק", "בהן", "את", "התנור", "אם", "חדש", "יותץ", "ואם", "ישן", "יוצן", "אפה", "בו", "את", "הפת", "אסורה", "בהנאה"]
def paragraph2 : List String := ["נתערבה", "באחרות", "כולן", "אסורות", "בהנאה", "ר\"א", "אומר", "יוליך", "הנאה", "לים", "המלח", "אמרו", "לו", "אין", "פדיון", "לעבודת", "כוכבים:"]

def words : List String := paragraph1 ++ paragraph2
abbrev ovenShattered (newOven kindledWithAshera : Bool) : Bool := newOven && kindledWithAshera
abbrev allLoavesForbidden (mingled eliezerView : Bool) : Bool := mingled && !eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 27).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 6 = ["אם", "חדש", "יותץ", "ואם", "ישן", "יוצן"]) ∧
    (ovenShattered true true = true ∧ ovenShattered false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 27).take 6 = ["ר\"א", "אומר", "יוליך", "הנאה", "לים", "המלח"]) ∧
    (allLoavesForbidden a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AsheraBreadMingledAndDeadSea
