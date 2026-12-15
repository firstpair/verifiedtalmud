import VerifiedTalmud.Catalog
/-! 38a:7. Use the reply’s classification of labor bleeding. Even a single day of menstruation in the interval prevents the universal conclusion. Limit the model to the two day types contrasted in the response to the objection about Rabbi Meir. -/
namespace Talmud.LongLaborAndTheKindOfDay
open Catalog

def words : List String := ["תנן", "כמה", "הוא", "קשויה", "ר\"מ", "אומר", "אפי'", "ארבעים", "וחמשים", "יום", "קשיא", "לתרוייהו", "מי", "קתני", "טהורה", "בכולן", "קשתה", "בימי", "נדתה", "נדה", "בימי", "זיבתה", "טהורה"]

inductive Day where | niddah | ziva deriving DecidableEq
abbrev pureOn (d : Day) := d = .ziva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (days : List Day) (h : Day.niddah ∈ days) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 6 = ["ר\"מ", "אומר", "אפי'", "ארבעים", "וחמשים", "יום"] ∧
     (words.drop 12).take 4 = ["מי", "קתני", "טהורה", "בכולן"]) ∧
    (¬ (∀ d ∈ days, pureOn d)) := by
  refine ⟨by decide, ?_⟩
  intro all; exact (by decide : ¬ pureOn .niddah) (all _ h)

theorem consequence (days : List Day) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 7 = ["קשתה", "בימי", "נדתה", "נדה", "בימי", "זיבתה", "טהורה"]) ∧
    ((∀ d ∈ days, pureOn d) ↔ Day.niddah ∉ days) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro all h; exact (by decide : ¬ pureOn .niddah) (all _ h)
  · intro h d hd; cases d
    · exact False.elim (h hd)
    · rfl

end Talmud.LongLaborAndTheKindOfDay
