import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GraveSpacing
open Catalog

/- SOURCE: Jerusalem Nazir 9:3:1–3. MODELING: For the three-site
test follow the English adjacent-gap reading and take both endpoints
inclusively. Measure one direction. The twenty-cubit extension is
conditional on a new finding at each endpoint. Isaac's question
concerns a separate distinction, prior designation of a grave. -/

def row (a b c : Nat) := a+4 ≤ b ∧ b ≤ a+8 ∧ b+4 ≤ c ∧ c ≤ b+8

def attribution3 : List String := ["רִבִּי", "יִצְחָק", "בַּר", "גּוּפְתָּא", "בְּעָא", "קוֹמֵי", "רִבִּי", "מָנָא.", "תַּנֵּי", "אַתְּ", "אֲמַר", "מְלַקֵּט", "עֶצֶם", "עֶצֶם", "וְהַכֹּל", "טָהוֹר.", "וָכָא", "אַתְּ", "אֲמַר", "הָכֵין.", "אֲמַר", "לֵיהּ.", "אֱמוֹר", "דְּבַתְרָהּ.", "אִם", "הִתְקִינוֹ", "לְקֶבֶר", "מִתְּחִילָּה", "יֵשׁ", "לוֹ", "תְּפוּסָה."]

def participant (p : Person) : Bool :=
  if p = «mana-grave-spacing» then decide ((attribution3.drop 6).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem possibleSpan (a c : Nat) :
    (∃ b, row a b c) ↔ a+8 ≤ c ∧ c ≤ a+16 := by
  constructor
  · rintro ⟨b,h⟩
    unfold row at h
    omega
  · intro h
    exact ⟨max (a+4) (c-8),by unfold row; omega⟩

theorem rigid (a c : Nat) (feasible : ∃ b, row a b c) :
    (∀ b d, row a b c → row a d c → b = d) ↔ c = a+8 ∨ c = a+16 := by
  have h := (possibleSpan a c).mp feasible
  unfold row
  constructor
  · intro k
    have := k (max (a+4) (c-8)) (min (a+8) (c-4)) (by omega) (by omega)
    omega
  · intros
    omega

def reach (start hits : Nat) := start + 20*(hits+1)

theorem extension (s n d : Nat) : reach s (n+d) = reach s n + 20*d := by
  unfold reach
  omega

def qualification (asker : Person) (prepared surrounding : Prop) :=
  asker = «rebbi-isaac-b-gufta» ∧ (prepared → surrounding)

theorem required (p : Prop) :
    (participant «mana-grave-spacing» = true) ∧
    ((∀ s, qualification «rebbi-isaac-b-gufta» p s → s) ↔ p) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun h => h p ⟨rfl,id⟩,fun hp _ h => h.2 hp⟩

theorem compatibleContexts {α : Type} (prepared clear : α → Prop) :
    (participant «mana-grave-spacing» = true) ∧
    ((∃ s : α → Prop,
      (∀ x, qualification «rebbi-isaac-b-gufta» (prepared x) (s x)) ∧
      (∀ x, clear x → ¬ s x)) ↔ (∀ x, prepared x → ¬ clear x)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨s,q,c⟩ x hp hc
    exact c x hc ((q x).2 hp)
  · exact fun h => ⟨prepared,fun _ => ⟨rfl,id⟩,fun x hc hp => h x hp hc⟩

end Talmud.GraveSpacing
