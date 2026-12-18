import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WindAndVisibility
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 12:6:5.
MODELING: Contrast a strict reading of the certificate's ground visibility with Abahu's sufficiency of visibility on exit. Assume the wind in the example prevents observation on the ground. -/

def reply (p : Person) (seen : Prop) (valid : Prop) := p=«rabbi-abahu» ∧ (seen → valid)

def requirement (ground : Prop) (valid : Prop) := valid → ground

def attribution5 : List String := ["תַּמָּן", "אָמְרִין.", "קָרְבַת", "קַדְמָנָא", "וְשָׁלְפַת", "סִיָּנֵיהּ", "מֵעִילּוֹי", "רִיגְלֵיהּ", "דִּימִינָא", "וְרַקָּת", "קַדְמָנָא", "רוֹק", "דְּמִיתְחֲזֵי", "עַל", "אַרְעָא.", "וְאָמְרָה", "כָּכָה", "יֵעָשֶׂה", "לָאִישׁ", "אֲשֶׁר", "לֹא", "יִבְנֶה", "אֶת", "בֵּית", "אָחִיו.", "אָמַר", "רִבִּי", "אַבָּהוּ.", "מִכֵּיוָן", "שֶׁנִּרְאֶה", "הָרוֹק", "שֶׁהוּא", "יוֹצֵא", "מִתּוֹךְ", "פִּיהָ", "אֲפִילוּ", "הַפְרִיחָתוֹ", "הָרוּחַ", "כָּשֵׁר.", "רָקָה", "דָם.", "רִבִּי", "בָּא", "בְשֵׁם", "רַב", "יְהוּדָה", "רִבִּי", "זְרִיקָן", "מַטֵּי", "בָהּ.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "אַבָּא", "בַּר", "אַבָּא", "רִבִּי", "זְעִירָא", "מַטֵּי", "בָהּ", "בְּשֵׁם", "שְׁמוּאֵל.", "אִם", "יֵשׁ", "בּוֹ", "צַחְצוּחִית", "שֶׁלְּרוֹק", "כָּשֵׁר.", "הַגִּידֶּמֶת", "בְּמָה", "הִיא", "חוֹלֶצֶת.", "בְּשִׁינֶּיהָ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution5.drop 41).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution5.drop 44).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «rabbi-zerika» then decide ((attribution5.drop 46).take 2 = ["רִבִּי", "זְרִיקָן"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution5.drop 50).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «avuha-di-shmuel» then decide ((attribution5.drop 53).take 3 = ["אַבָּא", "בַּר", "אַבָּא"]) else
  if p = «rav-zera» then decide ((attribution5.drop 56).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «shmuel-(amora)» then decide ((attribution5.drop 60).take 2 = ["בְּשֵׁם", "שְׁמוּאֵל."]) else
  false

theorem weatherCounterexample (seen : Prop) (ground : Prop) (wind : Prop) (valid : Prop) : (participant «rabbi-abba» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-zerika» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «avuha-di-shmuel» = true ∧
     participant «rav-zera» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (reply «rabbi-abahu» seen valid → seen → wind → (wind → ¬ground) → ¬requirement ground valid) := by
  refine ⟨by decide, ?_⟩
  unfold reply requirement at *
  grind

theorem reconciliationCriterion (seen : Prop) (ground : Prop) (valid : Prop) : (participant «rabbi-abba» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-zerika» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «avuha-di-shmuel» = true ∧
     participant «rav-zera» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (reply «rabbi-abahu» seen valid → seen → (requirement ground valid ↔ ground)) := by
  refine ⟨by decide, ?_⟩
  unfold reply requirement at *
  grind

end Talmud.WindAndVisibility
