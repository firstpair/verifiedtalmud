import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FieldCooking
open Catalog

/- SOURCE: Jerusalem Maasrot 4:1:1,4–5.
MODELING: Contrast processing grain without the owner's knowledge
with the proposed extension to cooking. The Hebrew contains a
supplement and the English reads the first action as unavoidable.
No decision about that premise is assumed. -/

def heap (teacher : Person) (ownerKnows : Prop) :=
  teacher = «rabbi-yochanan-b-napacha» ∨
    (teacher = «rabbi-shimon-b-lakish» ∧ ownerKnows)

def attribution4 : List String := ["כָּבַשׁ", "וְשָׁלַק", "שֶׁלֹּא", "מִדַּעַת", "הַבְּעָלִים", "תַּפְלוּגְתָא", "דְּרִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "דְּאִיתְפַּלְּגוּן", "הַמְמָרֵחַ", "כְּרִיּוֹ", "שֶׁל", "חֲבֵירוֹ", "שֶׁלֹּא", "מִדַּעְתּוֹ", "רִבִּי", "יוֹחָנָן", "אָמַר", "נִטְבַּל", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "לֹא", "נִטְבַּל.", "אָמַר", "רִבִּי", "יוּדָן", "תַּמָּן", "אֵיפְשַׁר", "לוֹ", "[שֶׁלֹּא", "לְמָרֵחַ", "בְּרַם", "הָכָא", "אֶיפְשַׁר", "לוֹ]", "שֶׁלֹּא", "לִכְבּוֹשׁ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((attribution4.drop 31).take 2 = ["רִבִּי", "יוּדָן"]) else
  false

theorem point (k : Prop) :
    (participant «rabbi-yudan» = true) ∧
    ((heap «rabbi-yochanan-b-napacha» k ↔ heap «rabbi-shimon-b-lakish» k) ↔ k) := by
  refine ⟨by decide, ?_⟩
  simp [heap,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]

def extendRule (teacher : Person) (comparable result : Prop) :=
  comparable → (result ↔ heap teacher False)

theorem forcedDifference (c : Prop) :
    (participant «rabbi-yudan» = true) ∧
    ((∀ a b, extendRule «rabbi-yochanan-b-napacha» c a →
      extendRule «rabbi-shimon-b-lakish» c b → ¬ (a ↔ b)) ↔ c) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    exact h False False (fun p => (n p).elim) (fun p => (n p).elim) Iff.rfl
  · intro c a b x y h
    exact (point False).2.mp (((x c).symm.trans h).trans (y c))

theorem noAutomaticTransfer (a b : Prop) :
    (participant «rabbi-yudan» = true) ∧
    (extendRule «rabbi-yochanan-b-napacha» False a ∧
    extendRule «rabbi-shimon-b-lakish» False b) := by
  refine ⟨by decide, ?_⟩
  exact ⟨False.elim,False.elim⟩

theorem secondTrigger (other : Prop) :
    (participant «rabbi-yudan» = true) ∧
    (((heap «rabbi-yochanan-b-napacha» False ∨ other) ↔
      (heap «rabbi-shimon-b-lakish» False ∨ other)) ↔ other) := by
  refine ⟨by decide, ?_⟩
  simp [heap,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]

end Talmud.FieldCooking
