import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TasteCountercase
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 6:1:11.
MODELING: Yohanan’s proposed necessary condition and the stated meat-in-milk counterexample. Do not treat acceptance of the objection as a final concession. -/

def rule (p : Person) (liable : Prop) (substance : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (liable → substance)

def limited (liable : Prop) (substance : Prop) (mixture : Prop) := liable ∧ ¬mixture → substance

def attribution11 : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כָּל", "נוֹתְנֵי", "טְעָמִים", "אֵין", "לוֹקִין", "עֲלֵיהֶן", "עַד", "שֶׁיִּטְעוֹם", "טַעַם", "מַמָּשׁוֹ", "שֶׁלְאִיסּוּר.", "הוֹתִיב", "רִבִּי", "חִיָיא", "בַּר", "יוֹסֵף", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "הֲרֵי", "בָּשָׂר", "בְּחָלָב", "וְלֹא", "טָעַם", "טַעַם", "מַמָּשׁוֹ", "שֶׁלְאִיסּוּר.", "וְאַתְּ", "אָמַר.", "לוֹקֶה.", "וְקִבְּלָהּ.", "וְאָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "קוֹמֵי", "רִבִּי", "זְעִירָה.", "מַאי", "וְקִבְּלָהּ.", "כְּאִינָּשׁ", "דְּאָמַר.", "בַּעַל", "דִּינָא", "קִבְּלֵיהּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution11.drop 0).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rav-hiyya-b-yosef» then decide ((attribution11.drop 17).take 4 = ["רִבִּי", "חִיָיא", "בַּר", "יוֹסֵף"]) else
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((attribution11.drop 37).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיה"]) else
  if p = «rav-zera» then decide ((attribution11.drop 42).take 2 = ["רִבִּי", "זְעִירָה."]) else
  false

theorem counterexample (liable : Prop) (substance : Prop) : (participant «rabbi-abahu» = true ∧
     participant «rav-hiyya-b-yosef» = true ∧
     participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rav-zera» = true) ∧
    (liable → ¬substance → ¬rule «rabbi-yochanan-b-napacha» liable substance) := by
  refine ⟨by decide, ?_⟩
  unfold rule at *
  grind

theorem scopeOfPossibleRepair (liable : Prop) (substance : Prop) (mixture : Prop) : (participant «rabbi-abahu» = true ∧
     participant «rav-hiyya-b-yosef» = true ∧
     participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rav-zera» = true) ∧
    (limited liable substance mixture ∧ ¬rule «rabbi-yochanan-b-napacha» liable substance ↔ mixture ∧ liable ∧ ¬substance) := by
  refine ⟨by decide, ?_⟩
  unfold rule limited at *
  grind

end Talmud.TasteCountercase
