import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HiddenIntention
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 3:4:10.
MODELING: Compare the mocking use of the words with Rabbi Abbahu's interpretation of the original motive. Known means accessible to human observation. The same utterance is stipulated in the comparison. -/

def reading (p : Person) (mockery : Prop) (tribes : Prop) (known : Prop) := p=«rabbi-abahu» ∧ tribes ∧ ¬known ∧ ¬mockery

def shortcut (spoken : Prop) (mockery : Prop) := spoken → mockery

def attribution10 : List String := ["אִשָּׁה", "פְרוּשָׁה.", "זוֹ", "שֶׁהִיא", "יוֹשֶׁבֶת", "וּמַלְעֶבֶת", "בְּדִבְרֵי", "תוֹרָה.", "וַתֹּאמֶר", "אֵלַי", "תָבוֹא.", "וַיִּשְׁכַּב", "עִמָּהּ", "בְּלַּיְלָה", "הוּא.", "אָמַר", "רִבִּי", "אַבָּהוּ.", "כִּבְיָכוֹל", "הָיָה", "בַמַּחֲשָׁבָה.", "הוּא", "לְבַדּוֹ", "הָיָה", "יוֹדֵעַ", "שֶׁלֹּא", "עָלַת", "עַל", "דַּעְתָּהּ", "אֶלָּא", "בִשְׁבִיל", "לְהַעֲמִיד", "שְׁבָטִים."]

def participant (p : Person) : Bool :=
  if p = «leah» then decide ((attribution10.drop 8).take 3 = ["וַתֹּאמֶר", "אֵלַי", "תָבוֹא."]) else
  if p = «jacob» then decide ((attribution10.drop 11).take 4 = ["וַיִּשְׁכַּב", "עִמָּהּ", "בְּלַּיְלָה", "הוּא."]) else
  false

theorem counterexampleToSurfaceInference (spoken : Prop) (mockery : Prop) (tribes : Prop) (known : Prop) : (participant «leah» = true ∧
     participant «jacob» = true) ∧
    (reading «rabbi-abahu» mockery tribes known → spoken → ¬shortcut spoken mockery ∧ ¬known) := by
  refine ⟨by decide, ?_⟩
  unfold reading shortcut at *
  grind

theorem limitOfMotiveTest (spoken : Prop) (mockery : Prop) (tribes : Prop) (known : Prop) : (participant «leah» = true ∧
     participant «jacob» = true) ∧
    (spoken → ¬mockery → (reading «rabbi-abahu» mockery tribes known ↔ tribes ∧ ¬known)) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

end Talmud.HiddenIntention
