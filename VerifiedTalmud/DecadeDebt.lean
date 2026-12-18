import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DecadeDebt
open Catalog
set_option autoImplicit false

/-! Offset to the next remission in a regular seven-year cycle.
The ten-year example does not identify the legal mechanism. -/
def occurs (years first atYear : Nat) :=
  atYear ≤ years ∧ ∃ k, atYear = first + 7*k

def attribution15 : List String := ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן", "בְשֵׁם", "רַב", "הַמַּלְוֶה", "אֶת", "חֲבֵירוֹ", "עַל", "מְנָת", "שֶׁלֹּא", "תְּשַׁמְּטֶינּוּ", "שְׁבִיעִית", "אֵין", "הַשְּׁבִיעִית", "מְשַׁמְּטָתוֹ.", "וְהָתַנִּינָן", "בֵּין", "נוֹתְנִין", "מִיכָּן", "וְעַד", "שְׁלֹשִׁים", "יוֹם", "וּבֵין", "נוֹתְנִין", "מִיכָּן", "וְעַד", "עֶשֶׂר", "שָׁנִים.", "וְיֵשׁ", "עֶשֶׂר", "שָׁנִים", "בְּלֹא", "שְׁמִיטָּה.", "אָמַר", "רַב", "הוּנָא", "אִתְפַּלְּגוּן", "רַב", "נַחְמָן", "בַּר", "יַעֲקֹב", "וְרַב", "שֵׁשֶׁת", "חַד", "אָמַר", "בְּמַלְוֶה", "עַל", "הַמַּשְכּוֹן.", "וְחָרָנָה", "אָמַר", "בְּכוֹתֵב", "לֹו", "פְּרוֹזְבּוֹל."]

def participant (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution15.drop 0).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן"]) else
  if p = «rav» then decide ((attribution15.drop 5).take 2 = ["בְשֵׁם", "רַב"]) else
  if p = «rav-huna» then decide ((attribution15.drop 37).take 2 = ["רַב", "הוּנָא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((attribution15.drop 40).take 4 = ["רַב", "נַחְמָן", "בַּר", "יַעֲקֹב"]) else
  if p = «rav-sheshet» then decide ((attribution15.drop 44).take 2 = ["וְרַב", "שֵׁשֶׁת"]) else
  false

theorem ten_years (d : Nat) (h : d ≤ 7) : (participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rav» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-sheshet» = true) ∧
    (∃ t, occurs 10 d t) := by
  refine ⟨by decide, ?_⟩
  exact ⟨d,by omega,0,by omega⟩

theorem twice (d : Nat) (l : 1 ≤ d) (h : d ≤ 7) :
    (participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rav» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-sheshet» = true) ∧
    ((∃ a b, a < b ∧ occurs 10 d a ∧ occurs 10 d b) ↔ d ≤ 3) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨a,b,ab,⟨_,k,rfl⟩,hb,j,rfl⟩
    omega
  · intro k
    exact ⟨d,d+7,by omega,⟨by omega,0,by omega⟩,by omega,1,by omega⟩

inductive Assignment where | pledgeFirst | documentFirst
def pledgeVoice : Assignment → Person
  | .pledgeFirst => «rav-nachman-b-yaakov»
  | .documentFirst => «rav-sheshet»
def documentVoice : Assignment → Person
  | .pledgeFirst => «rav-sheshet»
  | .documentFirst => «rav-nachman-b-yaakov»

def explains (a : Assignment) (p : Person) (secured written : Prop) :=
  (p = pledgeVoice a ∧ secured) ∨ (p = documentVoice a ∧ written)

theorem robust (s w : Prop) :
    (participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rav» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-sheshet» = true) ∧
    ((∀ a, explains a «rav-sheshet» s w) ↔ s ∧ w) := by
  refine ⟨by decide, ?_⟩
  have h : «rav-sheshet» ≠ «rav-nachman-b-yaakov» := by decide
  constructor
  · intro k
    have x := k .pledgeFirst
    have y := k .documentFirst
    simp [explains,pledgeVoice,documentVoice,h] at x y
    exact ⟨y,x⟩
  · rintro ⟨s,w⟩ a
    cases a <;> simp [explains,pledgeVoice,documentVoice,s,w]

theorem anonymous_solution (a : Assignment) (s w : Prop) :
    (participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rav» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-sheshet» = true) ∧
    ((explains a «rav-nachman-b-yaakov» s w ∨ explains a «rav-sheshet» s w) ↔ s ∨ w) := by
  refine ⟨by decide, ?_⟩
  cases a <;> simp [explains,pledgeVoice,documentVoice] <;> grind

theorem no_attribution :
    (participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rav» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-sheshet» = true) ∧
    (¬ ∃ p, ∀ a, explains a p True False) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨p,h⟩
  have x := h .pledgeFirst
  have y := h .documentFirst
  simp [explains,pledgeVoice] at x y
  exact (by decide : «rav-nachman-b-yaakov» ≠ «rav-sheshet») (x.symm.trans y)

end Talmud.DecadeDebt
