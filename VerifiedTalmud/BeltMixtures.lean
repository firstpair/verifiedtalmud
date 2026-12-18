import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BeltMixtures
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 7:3:3.
MODELING: Test mixture in the common belt and two high-priestly contexts. Both agree about the high priest regardless of date. -/

def rabbiView (p : Person) (high : Prop) (atonement : Prop) := p=rabi ∧ (¬high ∨ ¬atonement)

def elazarView (p : Person) (high : Prop) (atonement : Prop) := p=«rabbi-elazar-b-shimon» ∧ high ∧ ¬atonement

def attribution3 : List String := ["תַּנֵּי", "רִבִּי", "חִיָיה.", "וּלְבֵשָׁם.", "וּבָלוּ", "שָׁם.", "שָׁם", "הָיוּ", "גְנוּזִין.", "שָׁם", "הָיוּ", "מַרְקִיבִין", "וְלֹא", "הָיוּ", "כְשֵׁירִים", "לְיוֹם", "הַכִּיפּוּרִים", "הַבָּא.", "[תַּנֵּי.", "רִבִּי", "דוֹסָא", "אוֹמֵר.", "כְּשֵׁרִים", "הֵם", "לְכֹהֵן", "הֶדְיוֹט.]", "תַּנֵּי.", "רִבִּי", "אוֹמֵר.", "שְׁתֵּי", "תְּשׁוּבוֹת", "בַּדָּבָר.", "אַחַת", "בְּבִגְדֵי", "כֹהֵן", "גַּדוֹל.", "וְאַחַת", "בְּבִגְדֵי", "כֹהֵן", "הֶדְיוֹט.", "תַּנֵּי.", "לֹא", "נֶחְלְקוּ", "רִבִּי", "וְרִבִּי", "אֶלְעָזָר", "בֵּירִבִּי", "שִׁמְעוֹן", "עַל", "אַבְנֵיטוֹ", "שֶׁלְּכֹהֵן", "גָּדוֹל", "בְּיוֹם", "הַכִּיפּוּרִים", "שֶׁהוּא", "שֶׁלְבּוּץ", "וְעַל", "שְׁאָר", "יְמוֹת", "הַשָּׁנָה", "שֶׁיֵּשׁ", "בּוֹ", "כִּלְאַיִם.", "וְעַל", "מַה", "נֶחְלְקוּ.", "עַל", "אַבְנֵיטוֹ", "שֶׁלְּכֹהֵן", "הֶדְיוֹט.", "שֶׁרִבִּי", "אוֹמֵר.", "יֵשׁ", "בּוֹ", "כִּלְאַיִם.", "וְרִבִּי", "אֶלְעָזָר", "בֵּירִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "אֵין", "בּוֹ", "כִּלְאַיִם.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "טַעֲמֵיהּ", "דְּרִבִּי.", "וְעָשִׂיתָ", "לְאַהֲרֹן", "וּלְבָנָיו", "כָּכָה", "כְּכֹל", "אֲשֶׁר", "צִוִּיתִי", "אוֹתָכָה.", "מַה", "בִגְדֵי", "אַהֲרֹן", "יֵשׁ", "בּוֹ", "כִּלְאַיִם.", "אַף", "בִּגְדֵי", "בָנָיו", "יֵשׁ", "בָּהֶן", "כִּלְאַיִם.", "מָה", "עֲבַד", "לָהּ", "רִבִּי", "אֶלְעָזָר", "בֵּירִבִּי", "שִׁמְעוֹן.", "מַה", "אַהֲרֹן", "בָּרָאוּי", "לוֹ.", "אַף", "בָּנָיו", "בָּרָאוּי", "לָהֶן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((attribution3.drop 1).take 2 = ["רִבִּי", "חִיָיה."]) else
  if p = «rabbi-dosa» then decide ((attribution3.drop 19).take 2 = ["רִבִּי", "דוֹסָא"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution3.drop 83).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-abahu» then decide ((attribution3.drop 87).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution3.drop 90).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «aaron» then decide ((attribution3.drop 95).take 1 = ["לְאַהֲרֹן"]) else
  false

theorem disputedOffice (high : Prop) (atonement : Prop) : (participant «rabbi-chiyya» = true ∧
     participant «rabbi-dosa» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «aaron» = true) ∧
    (rabbiView rabi high atonement ∧ ¬elazarView «rabbi-elazar-b-shimon» high atonement ↔ ¬high) := by
  refine ⟨by decide, ?_⟩
  unfold rabbiView elazarView at *
  grind

theorem sharedException (high : Prop) (atonement : Prop) : (participant «rabbi-chiyya» = true ∧
     participant «rabbi-dosa» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «aaron» = true) ∧
    (high → (¬rabbiView rabi high atonement ∧ ¬elazarView «rabbi-elazar-b-shimon» high atonement ↔ atonement)) := by
  refine ⟨by decide, ?_⟩
  unfold rabbiView elazarView at *
  grind

end Talmud.BeltMixtures
