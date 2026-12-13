import VerifiedTalmud.Catalog
/-! Taanit 23a:18 and 23b:8. SOURCE: matching frame around the expressions
bar berei and bar beratei. MODEL: a local decoder for these two complete strings.
Record the intervening child, not the gender of the grandchild. -/
namespace Talmud.RainKin
open Catalog

def firstLine : List String := ["אבא", "חלקיה", "בר", "בריה", "דחוני", "המעגל"]
def secondLine : List String := ["חנן", "הנחבא", "בר", "ברתיה", "דחוני", "המעגל"]

inductive Via where | son | daughter deriving DecidableEq
open Via

def readLink : List String → Option (Person × Via × Person)
  | ["אבא","חלקיה","בר","בריה","דחוני","המעגל"] => some («abba-hilkiyah», son, «choni-hameagel1»)
  | ["חנן","הנחבא","בר","ברתיה","דחוני","המעגל"] => some («chanan-hanechba», daughter, «choni-hameagel1»)
  | _ => none

def recorded (p : Person) (v : Via) (g : Person) :=
  readLink firstLine = some (p,v,g) ∨ readLink secondLine = some (p,v,g)

theorem first : readLink firstLine = some («abba-hilkiyah», son, «choni-hameagel1») := by decide
theorem second : readLink secondLine = some («chanan-hanechba», daughter, «choni-hameagel1») := by decide

theorem shared (p : Person) (v : Via) (g : Person) (h : recorded p v g) :
    g = «choni-hameagel1» := by
  simp [recorded,first,second] at h
  rcases h with h|h <;> exact h.2.2.symm

theorem viaSon (p : Person) : recorded p son «choni-hameagel1» ↔ p = «abba-hilkiyah» := by
  simp [recorded,first,second,eq_comm]

theorem viaDaughter (p : Person) : recorded p daughter «choni-hameagel1» ↔ p = «chanan-hanechba» := by
  simp [recorded,first,second,eq_comm]

theorem noSwap : ¬recorded «abba-hilkiyah» daughter «choni-hameagel1» ∧ ¬recorded «chanan-hanechba» son «choni-hameagel1» := by
  rw [viaDaughter,viaSon]
  decide

end Talmud.RainKin
