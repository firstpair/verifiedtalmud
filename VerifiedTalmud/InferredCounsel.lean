import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.InferredCounsel
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 3:4:11.
MODELING: Separate the scribe's causal explanation of loss of support from Eleazar's denial of intent. The model concerns the narrated case, without generalizing the legal premise. -/

def denial (p : Person) (intended : Prop) := p=«rabbi-elazar-b-pedat» ∧ ¬intended

def sequence (demand : Prop) (support : Prop) (outcome : Prop) := outcome ∧ (outcome → demand) ∧ (demand → ¬support)

def attribution11 : List String := ["וּמַכַּת", "פְּרוּשִׁים.", "זֶה", "שֶׁהוּא", "נוֹתֵן", "עֵצָה", "לִיתוֹמִים", "לְהַבְרִיחַ", "מְזוֹנוֹת", "מִן", "הָאַלְמָנָה.", "כְּהָדָא", "אַרְמַלְתָּא", "דְרִבִּי", "שׁוּבְתַי", "הֲוָות", "מְבַזְבְזָה", "בְּנִיכְסַיָיא.", "אֲתוֹן", "יָתְמַיָיא", "וְקָרְבוֹן", "לְרִבִּי", "אֶלְעָזָר.", "אָמַר", "לוֹן.", "וּמַה", "נַעֲבִיד", "לְכוֹן", "וְאַתּוּן", "שַׁטְיָין.", "נְפַק", "כְּתוֹבָה.", "אָמַר", "לוֹן.", "נֵימַר", "לְכוֹן", "מֵימַר.", "עִיבְדּוֹן", "גַּרְמֵיכוֹן", "מְזַבְּנִין.", "וְהִיא", "תָבְעָה", "פּוֹרְנֶה", "וּמוֹבְדָה", "מְזוֹנָהּ.", "עָבְדִין", "כֵּן.", "בְּרוֹמֲשָׁא", "אָתָת", "וּקְרֵבַת", "גַּבֵּי", "רִבִּי", "אֶלְעָזָר.", "אָמַר.", "זוּ", "מַכַּת", "פְּרוּשִׁין", "נָגְעוּ", "בָהּ.", "יָבוֹא", "עָלַי", "אִם", "נִתְכַּוַונְתִּי", "לְכָךְ."]

def participant (p : Person) : Bool :=
  if p = «rebbi-sabbatai» then decide ((attribution11.drop 13).take 2 = ["דְרִבִּי", "שׁוּבְתַי"]) else
  false

theorem causationVersusIntent (intended : Prop) (demand : Prop) (support : Prop) (outcome : Prop) : (participant «rebbi-sabbatai» = true) ∧
    (sequence demand support outcome → denial «rabbi-elazar-b-pedat» intended → demand ∧ ¬support ∧ ¬(¬support → intended)) := by
  refine ⟨by decide, ?_⟩
  unfold denial sequence at *
  grind

theorem preservedSupport (demand : Prop) (support : Prop) (outcome : Prop) : (participant «rebbi-sabbatai» = true) ∧
    ((demand → ¬support) → (outcome → demand) → support → ¬demand ∧ ¬outcome) := by
  refine ⟨by decide, ?_⟩
  grind

end Talmud.InferredCounsel
