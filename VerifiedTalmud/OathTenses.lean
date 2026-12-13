import VerifiedTalmud.Catalog
/-! 21a:4. CLASSIFICATION In the report through Yirmeya and Abbahu, compare broken oaths about eating. A contradiction of a publicly known fact is a separate case. -/
namespace Talmud.OathTenses
open Catalog

inductive Warning where | falseOath | breakWord | vain deriving DecidableEq
def classify (p : Person) (known future : Bool) : Option Warning :=
  if p ≠ «rabbi-yochanan-b-napacha» then none else if known then some .vain else
    if future then some .breakWord else some .falseOath
def breach (p : Person) (future asserted actual : Bool) :=
  if asserted = actual then none else classify p false future

theorem polarity (f a : Bool) : breach «rabbi-yochanan-b-napacha» f a (!a) = breach «rabbi-yochanan-b-napacha» f (!a) a := by
  cases a <;> cases f <;> decide

theorem recoverTense (f g a b : Bool) :
    breach «rabbi-yochanan-b-napacha» f a (!a) = breach «rabbi-yochanan-b-napacha» g b (!b) ↔ f = g := by
  cases a <;> cases b <;> cases f <;> cases g <;> decide

theorem publicFact (f g a : Bool) :
    classify «rabbi-yochanan-b-napacha» true f ≠ breach «rabbi-yochanan-b-napacha» g a (!a) := by
  cases a <;> cases f <;> cases g <;> decide

end Talmud.OathTenses
