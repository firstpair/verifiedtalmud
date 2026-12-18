import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwoDegreesOfChoice
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:1:11.
MODELING: Represent Yohanan's comparison by a sufficient degree of preparation. For otherwise eligible acts the concession covers reaching adequacy, not a further increment. -/

def test (p : Person) (need : Nat) (extent : Nat) (allowOverride : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (allowOverride ↔ extent=need)

def shared (need : Nat) (extent : Nat) := extent≥need

def attribution11 : List String := ["מִיחוּי", "קְרָבָיו.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "כֹּל", "פָּעַל", "יְי", "לַמַּעֲנֵהוּ.", "שֶׁלֹּא", "יְהֵא", "נִרְאֶה", "כְנוֹטֵל", "אֵימוֹרִין", "מִתּוֹךְ", "זֶבַח", "מְנוּוָל.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "הַפְשֵׁיטוֹ", "דוֹחֶה", "אֶת", "הַשַּׁבָּת.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה", "אוֹמֵר.", "בַּשַּׁבָּת", "הָיָה", "מַפְשִׁיט", "אֶת", "הֶחָזֶה.", "מַה", "טַעֲמֵיהּ", "דְּרִבִּי", "יִשְׁמָעֵאל.", "שֶׁלֹּא", "יְהֵא", "נִרְאֶה", "כְנוֹטֵל", "אֵימוֹרִין", "מִתּוֹךְ", "זֶבַח", "מְנוּוָל.", "מַה", "עֲבַד", "לָהּ", "רִבִּי", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה.", "מִתּוֹךְ", "שֶׁהוּא", "הוֹפְכוֹ", "אֵינוֹ", "כְנוֹטֵל", "אֵימוֹרִין", "מִתּוֹךְ", "זֶבַח", "מְנוּוָל.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "רִבִּי", "יִשְׁמָעֵאל", "וְרִבִּי", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה", "אָמְרוּ", "דָבָר", "אֶחָד.", "כְּמַה", "דְרִבִּי", "יִשְׁמָעֵאל", "אָמַר.", "מוּבְחַר", "דּוֹחֶה.", "אֵין", "מוּבְחַר", "מִן", "הַמּובְחַר", "דּוֹחֶה.", "[כָּךְ", "רִבִּי", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָא", "אוֹמֵר.", "מוּבְחַר", "דּוֹחֶה.", "אֵין", "מוּבְחַר", "מִן", "הַמּובְחַר", "דּוֹחֶה.", "אִין", "תֹּאמַר.", "מוּבְחַר", "הוּא.", "יִקְרְעֶנּוּ", "וְיוֹצִיא", "אֵימוֹרָיו.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "לֹא", "אַתְיָיא", "אֶלָּא", "כְרִבִּי", "שִׁמְעוֹן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution11.drop 17).take 3 = ["תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל."]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((attribution11.drop 24).take 9 = ["תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution11.drop 123).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  if p = «shimon-bar-yochai» then decide ((attribution11.drop 130).take 2 = ["כְרִבִּי", "שִׁמְעוֹן."]) else
  false

theorem whenAdequacyFailsToDecide (need : Nat) (extent : Nat) (allowOverride : Prop) : (participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (test «rabbi-yochanan-b-napacha» need extent allowOverride → shared need extent → (¬allowOverride ↔ need<extent)) := by
  refine ⟨by decide, ?_⟩
  unfold test shared at *
  grind

theorem criticalDifference (need : Nat) (extent : Nat) (allowOverride : Prop) : (participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (test «rabbi-yochanan-b-napacha» need extent allowOverride → ∀ n : Nat, test «rabbi-yochanan-b-napacha» n extent (¬allowOverride) → n≠need) := by
  refine ⟨by decide, ?_⟩
  unfold test at *
  grind

end Talmud.TwoDegreesOfChoice
