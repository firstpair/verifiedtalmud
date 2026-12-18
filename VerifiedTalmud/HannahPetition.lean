import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-! Berakhot 31b:9–13, Sotah 26a:7–8 and Jerusalem Sotah 3:4:5.
SOURCE: compare who gives the first reading, who objects and which
examples occur in the direct answers. The preliminary list in Berakhot
31b:11 differs from the baraita at 31b:12. These are literary comparisons,
not biological assertions or endorsements of the comparisons. -/
namespace Talmud.HannahPetition
open Catalog

inductive Report where | prayer | ordeal | west
  deriving DecidableEq
open Report
inductive Motif where | conceive | ease | twins | sons
  deriving DecidableEq
open Motif

-- For the third version record the transmitter, Rabbi Judah,
-- who speaks in the name of Rabbi Eleazar ben Mattiah.
def voice : Report → Person
  | prayer => «rabbi-yishmael-b-elisha»
  | ordeal => «rabbi-akiva»
  | west => «rabbi-yehudah-b-ilai»

def objects : Report → Person
  | prayer => «rabbi-akiva»
  | ordeal => «rabbi-yishmael-b-elisha»
  | west => «rabbi-shimon-b-lakish»

def matchesPair (x y : Report) := voice x = objects y ∧ objects x = voice y

def attribution5 : List String := ["תַּנֵּי.", "רִבִּי", "יוּדָה", "אוֹמֵר", "בְּשֵׁם", "רִבִּי", "לָעְזָר", "בֶּן", "מַתְּיָה.", "הֲרֵי", "הוּא", "אוֹמֵר", "וְאִם", "לֹא", "נִטְמְאָה", "הָאִשָּׁה", "וּטְהוֹרָה", "הִיא.", "וְכִי", "אֵין", "אָנוּ", "יוֹדְעִין", "שֶׁאִם", "לֹא", "נִטְמְאָה", "הָאִשָּׁה", "שֶׁהִיא", "טְהוֹרָה.", "וּמַה", "תַּלְמוּד", "לוֹמַר", "וּטְהוֹרָה", "הִיא.", "אֶלָּא", "סוֹף", "הַמָּקוֹם", "פּוֹרֵעַ", "בָהּ", "תַּחַת", "נִיווּלָהּ.", "שֶׁאִם", "הָיְתָה", "עֲקָרָה", "נִפְקֶדֶת.", "יוֹלֶדֶת", "בְּצַעַר", "יוֹלֶדֶת", "בְּרֵיוַח.", "כְּאוּרִים", "יוֹלֶדֶת", "נָאִים.", "שְׁחוֹרִים", "יוֹלֶדֶת", "לְבָנִים.", "קְצָרִים", "יוֹלֶדֶת", "אֲרוּכִים.", "נְקֵיבוֹת", "יוֹלֶדֶת", "זְכָרִים.", "אֶחָד", "יוֹלֶדֶת", "שְׁנַיִם.", "אָמַר", "לוֹ", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "אִם", "כֵּן", "יֵלְכוּ", "כָל", "הַנָּשִׁים", "וְיִתְקַלְקְלוּ", "בִּשְׁבִיל", "שֶׁיִּפָּקֵדוּ.", "וְלֵית", "לְרִבִּי", "שִׁמְעוֹן", "וְנִקְּתָה", "וְנִזְרְעָה", "זֶרַע.", "אִית", "לֵיהּ.", "זֶרַע", "כָּשֵׁר", "לֹא", "זֶרַע", "פָּסוּל."]

def participant (p : Person) : Bool :=
  if p = «rebbi-eleazar-b-matthias» then decide ((attribution5.drop 5).take 4 = ["רִבִּי", "לָעְזָר", "בֶּן", "מַתְּיָה."]) else
  false

theorem reversal (w : Report) :
    matchesPair prayer w ↔ w = ordeal := by unfold matchesPair; cases w <;> decide

theorem two_roles (p : Person) :
    ((∃ r, voice r = p) ∧ (∃ s, objects s = p)) ↔
    p = «rabbi-akiva» ∨ p = «rabbi-yishmael-b-elisha» := by
  constructor
  · rintro ⟨⟨r,rfl⟩,s,h⟩
    cases r <;> cases s <;> first | decide | revert h; decide
  · rintro (rfl|rfl)
    · exact ⟨⟨ordeal,rfl⟩,prayer,rfl⟩
    · exact ⟨⟨prayer,rfl⟩,ordeal,rfl⟩

def gives (r : Report) (p : Person) (m : Motif) : Prop :=
  (voice r = p ∧ (m = conceive ∨ r = west)) ∨
  (objects r = p ∧ (match r with
    | prayer => m = ease ∨ m = twins
    | ordeal => m = ease ∨ m = sons
    | west => False))

theorem conception (r : Report) (p : Person) : gives r p conceive ↔ voice r = p := by
  cases r <;> simp [gives]

theorem named_argument (r : Report) :
    (gives r «rabbi-yishmael-b-elisha» conceive ↔ r = prayer) ∧
    (gives r «rabbi-akiva» conceive ↔ r = ordeal) := by
  simp only [conception]
  cases r <;> decide

theorem combined (r : Report) (p : Person) :
    (participant «rebbi-eleazar-b-matthias» = true) ∧
    ((gives r p conceive ∧ gives r p ease) ↔
      r = west ∧ p = «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  rw [conception]
  have n : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  cases r <;> simp [gives,voice,objects] <;>
    first | grind | exact eq_comm

theorem western_objection (m : Motif) :
    (participant «rebbi-eleazar-b-matthias» = true) ∧
    (gives west «rabbi-yehudah-b-ilai» m ∧ ¬ gives west «rabbi-shimon-b-lakish» m) := by
  refine ⟨by decide, ?_⟩
  simp [gives,voice,objects,show «rabbi-yehudah-b-ilai» ≠ «rabbi-shimon-b-lakish» by decide]

theorem overlapping_examples (m : Motif) :
    (gives prayer «rabbi-akiva» m ∧ gives ordeal «rabbi-yishmael-b-elisha» m) ↔ m = ease := by
  cases m <;> simp [gives,voice,objects,show «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» by decide,
    show «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» by decide]

theorem different_examples (m : Motif) :
    (gives prayer «rabbi-akiva» m ↔ ¬ gives ordeal «rabbi-yishmael-b-elisha» m) ↔
    m = twins ∨ m = sons := by
  cases m <;> simp [gives,voice,objects,show «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» by decide,
    show «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» by decide]

-- Hannah's argument relies specifically on the conception reading.
def supports (petitioner husband teacher : Person) (cleared : Prop) :=
  petitioner = «hannah» ∧ husband = «elkanah» ∧ cleared ∧ gives prayer teacher conceive

theorem petition (t : Person) (c : Prop) :
    supports «hannah» «elkanah» t c ↔ c ∧ t = «rabbi-yishmael-b-elisha» := by
  simp [supports,conception,voice,eq_comm]

theorem not_transferable (c : Prop) :
    gives ordeal «rabbi-akiva» conceive ∧ ¬ supports «hannah» «elkanah» «rabbi-akiva» c := by
  simp [petition,conception,voice,show «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» by decide]

end Talmud.HannahPetition
