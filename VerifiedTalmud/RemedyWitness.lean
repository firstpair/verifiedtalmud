import VerifiedTalmud.Catalog

namespace Talmud.RemedyWitness
open Catalog

/- SOURCE: Jerusalem Shabbat 14:4:9–10,14.
MODELING: The key rabbi-yonatan records only the unqualified
name יונתן in 14:4:9. The English witness and a parallel passage in
Jerusalem Avodah Zarah 2:2:8 read Yohanan. Keep provenance, request,
knowledge and conduct distinct. Formalize the scope of the arguments,
with no medical implications or practical ruling. -/

structure Case where
  namedSource : Prop
  actualSource : Prop
  aware : Prop

-- True represents the class of source whose use is in dispute.
def explicitRule (via source : Person) (barred : Case → Prop) :=
  via = «rabbi-yaakov-b-idi» ∧ source = «rabbi-yonatan» ∧
  ∀ c, c.namedSource → c.actualSource → barred c

def question (asker : Person) (c : Case) :=
  asker = «rabbi-pinchas» ∧ ¬ c.namedSource ∧ c.actualSource

theorem twoExtensions (c : Case) (h : question «rabbi-pinchas» c) :
    ∃ p q, explicitRule «rabbi-yaakov-b-idi» «rabbi-yonatan» p ∧
      explicitRule «rabbi-yaakov-b-idi» «rabbi-yonatan» q ∧ p c ∧ ¬ q c := by
  exact ⟨fun x => x.actualSource, fun x => x.namedSource ∧ x.actualSource,
    ⟨rfl,rfl,fun _ _ a => a⟩,⟨rfl,rfl,fun _ b a => ⟨b,a⟩⟩,h.2.2,fun k => h.2.1 k.1⟩

def testimony (subject : Person) (c : Case) (drank : Prop) :=
  subject = «rabbi-yonah» ∧ drank ∧ (c.aware → ¬ drank)

theorem information (c : Case) :
    (∃ d, testimony «rabbi-yonah» c d) ↔ ¬ c.aware := by
  constructor
  · rintro ⟨d,_,h,k⟩ a
    exact k a h
  · exact fun h => ⟨True,rfl,trivial,fun a => (h a).elim⟩

theorem noInferenceFromRefusal :
    ¬ ∀ aware refused : Prop, (aware → refused) → refused → aware := by
  exact fun h => h False True (fun _ => trivial) trivial

theorem conductInsufficient (c : Case) (d : Prop)
    (k : testimony «rabbi-yonah» c d) (h : question «rabbi-pinchas» c) :
    ¬ ∀ p, explicitRule «rabbi-yaakov-b-idi» «rabbi-yonatan» p →
      (d → ¬ p c) := by
  intro all
  obtain ⟨p,_,a,_,b,_⟩ := twoExtensions c h
  exact all p a k.2.1 b

def consistent (x : Case) (policy : Case → Prop) (drank : Prop) :=
  x.aware → policy x → ¬ drank

theorem limitedEvidence (c : Case) (d : Prop) (h : testimony «rabbi-yonah» c d) :
    ∀ p, consistent c p d := by
  have n := (information c).mp ⟨d,h⟩
  exact fun _ a => (n a).elim

-- Can a decision based on present marital status alone distinguish
-- the refused request from the case of Bar Koha?
def distinguishes (judge allowed : Person) (first second : Bool) (rule : Bool → Prop) :=
  judge = «rabbi-elazar-b-pedat» ∧ allowed = «bar-koha-the-carpenter» ∧
    ¬ rule first ∧ rule second

theorem statusAlone (a b : Bool) :
    (∃ r, distinguishes «rabbi-elazar-b-pedat» «bar-koha-the-carpenter» a b r) ↔ a ≠ b := by
  constructor
  · rintro ⟨r,_,_,n,h⟩ e
    exact n (e.symm ▸ h)
  · exact fun h => ⟨fun x => x = b,rfl,rfl,h,rfl⟩

theorem pastDistinction (pastFirst pastSecond : Bool) :
    (∃ r : Bool → Bool → Prop, ¬ r false pastFirst ∧ r false pastSecond) ↔
      pastFirst ≠ pastSecond := by
  constructor
  · rintro ⟨_,n,h⟩ e
    exact n (e.symm ▸ h)
  · exact fun h => ⟨fun _ y => y = pastSecond,h,rfl⟩

-- The later report explicitly gives an intermediary in the chain.
def relayed (asker speaker via source : Person) (cites : Person → Person → Prop) :=
  asker = «rav-zera» ∧ via = «rabbi-yochanan-b-napacha» ∧ source = «bar-pedaiah» ∧
    cites speaker via ∧ cites via source

theorem intermediary (speaker : Person) (distinct : speaker ≠ «rabbi-yochanan-b-napacha») :
    ∃ h, relayed «rav-zera» speaker «rabbi-yochanan-b-napacha» «bar-pedaiah» h ∧
      ¬ h speaker «bar-pedaiah» := by
  refine ⟨fun x y => x = «rabbi-yochanan-b-napacha» ∨ y = «rabbi-yochanan-b-napacha»,
    ⟨rfl,rfl,rfl,.inr rfl,.inl rfl⟩,?_⟩
  rintro (e|e)
  · exact distinct e
  · simp [«bar-pedaiah»,«rabbi-yochanan-b-napacha»] at e

end Talmud.RemedyWitness
