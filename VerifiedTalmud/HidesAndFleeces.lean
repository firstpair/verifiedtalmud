import VerifiedTalmud.Catalog
/-! Jerusalem Shabbat 4:2:1–2. SOURCE: Yehuda ben Pazi in the name
of Yonatan limits the hides permission. Yehuda and Yohanan limit the
fleeces prohibition. MODEL: distinguish where each stated rule applies
from a full decision outside that domain. The keys record unqualified
names and do not identify a generation. -/
namespace Talmud.HidesAndFleeces
open Catalog

def hideWords : List String := ["רִבִּי", "יוּדָה", "בֶּן", "פָּזִי", "בְשֵׂם", "רִבִּי", "יוֹנָתָן."]
def fleeceWords : List String := ["רִבִּי", "יוּדָה", "וְרִבִּי", "יוֹחָנָן."]

inductive Material | hide | fleece deriving DecidableEq
inductive Place | home | store deriving DecidableEq
open Material Place
def scope (p : Person) (m : Material) (l : Place) (mayMove : Bool) :=
  (p=«rabbi-yonatan» ∧ m=hide ∧ l=home ∧ mayMove=true) ∨
  (p=«rabbi-yochanan-b-napacha» ∧ m=fleece ∧ l=store ∧ mayMove=false)

def consistent (rule : Material → Place → Bool) :=
  ∀ p m l b, scope p m l b → rule m l=b

theorem attributions :
    hideWords=["רִבִּי","יוּדָה","בֶּן","פָּזִי","בְשֵׂם","רִבִּי","יוֹנָתָן."] ∧
    fleeceWords=["רִבִּי","יוּדָה","וְרִבִּי","יוֹחָנָן."] ∧
    scope «rabbi-yonatan» hide home true ∧ scope «rabbi-yochanan-b-napacha» fleece store false := by
  unfold scope
  decide

theorem forced (rule : Material → Place → Bool) :
    consistent rule ↔ rule hide home=true ∧ rule fleece store=false := by
  constructor
  · exact fun h => ⟨h _ _ _ _ attributions.2.2.1,h _ _ _ _ attributions.2.2.2⟩
  · rintro ⟨a,b⟩ p m l d (⟨_,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl⟩)
    · exact a
    · exact b

theorem remaining (a b : Bool) :
    ∃ rule, consistent rule ∧ rule hide store=a ∧ rule fleece home=b := by
  refine ⟨fun m l => match m,l with
    | .hide,.home => true
    | .fleece,.store => false
    | .hide,.store => a
    | .fleece,.home => b, ?_, rfl, rfl⟩
  rw [forced]
  exact ⟨rfl,rfl⟩

theorem locationOnly (f : Place → Bool) :
    consistent (fun _ l => f l) ↔ f home=true ∧ f store=false := forced _

theorem notUniform (b : Bool) : ¬consistent (fun _ _ => b) := by
  rw [forced]
  cases b <;> decide

theorem sourcesDiffer (a b : Bool) (p q : Person)
    (h : scope p hide home a) (i : scope q fleece store b) :
    p=«rabbi-yonatan» ∧ q=«rabbi-yochanan-b-napacha» ∧ p≠q ∧ a≠b := by
  have d : «rabbi-yonatan» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold scope at *
  grind

end Talmud.HidesAndFleeces
