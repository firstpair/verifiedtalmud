import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BasinNight
open Catalog

/- SOURCE: Jerusalem Yoma 2:1:13.
MODELING: Use loss of validity for hands and for the basin as
two independent propositions. Preserve the initial analogy, the
objection and the final qualification. Do not transfer the disputed
scope of the last words to an entire night and day. -/

def analogy (speaker : Person) (hands basin : Prop) :=
  speaker = «rebbi-hilfai» ∧ (¬ hands → ¬ basin)

def challenge (teacher : Person) (hands basin : Prop) :=
  teacher = «rabbi-elazar-b-shimon» ∧ ¬ hands ∧ basin

def attribution13 : List String := ["חִילְפַיי", "אָמַר.", "כְּשֵׁם", "שֶׁאֵין", "הַלִּינָּה", "פוֹסֶלֶת", "בַּיָּדַיִם", "כָּךְ", "אֵין", "הַלִּינָּה", "פוֹסֶלֶת", "בַּכִּיּוֹר.", "מַתְנִיתָה", "פְלִיגָא", "עַל", "רִבִּי", "חִילְפַיי.", "קִידֵּשׁ", "יָדָיו", "וְרַגְלָיו", "בַּיּוֹם", "אֵינוֹ", "צָרִיךְ", "לְקַדֵּשׁ", "בַּלַּיְלָה.", "בַּלַּיְלָה", "צָרִיךְ", "לְקַדֵּשׁ", "בַּיּוֹם.", "דִּבְרֵי", "רִבִּי.", "רִבִּי", "לָעְזָר", "בֵּירִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "אֲפִילוּ", "עָסוּק", "בָּעֲבוֹדָה", "כָּל", "שְׁלֹשָׁה", "אֵינוֹ", "צָרִיךְ", "לְקַדֵּשׁ", "יָדָיו", "וְרַגְלָיו.", "שֶׁאֵין", "הַלִּינָּה", "פוֹסֶלֶת", "בַּיָּדַיִם.", "הָא", "בַכִּיּוֹר", "פּוֹסֶלֶת.", "תַּלְמִידוֹי", "דְרִבִּי", "יוֹחָנָן", "בְּשֵׁם", "חִילְפַיי.", "הָכֵינִי.", "קִידֵּשׁ", "יָדָיו", "וְרַגְלָיו", "כול׳.", "שֶׁאֵין", "הַלִּינָּה", "פוֹסֶלֶת", "בַּיָּדַיִם.", "הָא", "בַכִּיּוֹר", "פּוֹסֶלֶת.", "וּבִלְבַד", "מִיּוֹם", "לַלַּיְלָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution13.drop 53).take 3 = ["תַּלְמִידוֹי", "דְרִבִּי", "יוֹחָנָן"]) else
  if p = «rabi» then decide ((attribution13.drop 29).take 2 = ["דִּבְרֵי", "רִבִּי."]) else
  false

theorem preciseFailure (h b : Prop) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabi» = true) ∧
    (¬ analogy «rebbi-hilfai» h b ↔ challenge «rabbi-elazar-b-shimon» h b) := by
  refine ⟨by decide, ?_⟩
  unfold analogy challenge
  grind

theorem sameScope :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabi» = true) ∧
    (¬ ∃ h b, analogy «rebbi-hilfai» h b ∧ challenge «rabbi-elazar-b-shimon» h b) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨h,b,k,e⟩
  exact (preciseFailure h b).2.mpr e k

theorem limitScope {I : Type} (hands basin scope : I → Prop) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabi» = true) ∧
    ((∀ i, scope i → analogy «rebbi-hilfai» (hands i) (basin i)) ↔
    (∀ i, challenge «rabbi-elazar-b-shimon» (hands i) (basin i) → ¬ scope i)) := by
  refine ⟨by decide, ?_⟩
  have hf (h b : Prop) := (preciseFailure h b).2
  simp only [← hf]
  grind

theorem distinctTransitions {I : Type} (a b : I) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabi» = true) ∧
    ((∃ h k : I → Prop, analogy «rebbi-hilfai» (h a) (k a) ∧
      challenge «rabbi-elazar-b-shimon» (h b) (k b)) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨h,k,u,v⟩ rfl
    exact (preciseFailure _ _).2.mpr v u
  · intro e
    exact ⟨fun _ => False,fun x => x = b,⟨rfl,fun _ => e⟩,⟨rfl,id,rfl⟩⟩

end Talmud.BasinNight
