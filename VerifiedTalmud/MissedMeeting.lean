import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MissedMeeting
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:9:10.
MODELING: Analyze Yohanan and Lakish's interpretation of the overheard words about Samuel. Distinguish desire from a possible subsequent meeting. -/

def reading (p : Person) (dead : Prop) (correct : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (correct → dead)

def meeting (dead : Prop) (met : Prop) := met → ¬dead

def attribution10 : List String := ["רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "הֲווּ", "מִתְחַמְּדִין", "מֶיחִמֵי", "אַפּוֹיי", "דִּשְׁמוּאֵל.", "אָמְרִין.", "נֵלֵךְ", "אַחַר", "שְׁמִיעַת", "בַּת", "קוֹל.", "עָבְרוּן", "קוֹמֵי", "סִידְרָא.", "שָׁמְעוּן", "קָלֵיהּ", "דְּטַלְיָיא", "וּשְׁמוּאֵל", "מֵת.", "וְסִיְימוּן.", "וְכֵן", "הַוָות", "לֵיהּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((attribution10.drop 2).take 4 = ["וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «shmuel-(amora)» then decide ((attribution10.drop 10).take 1 = ["דִּשְׁמוּאֵל."]) else
  if p = «samuel-(prophet)» then decide ((attribution10.drop 23).take 2 = ["וּשְׁמוּאֵל", "מֵת."]) else
  false

theorem consequenceOfConfirmation (dead : Prop) (met : Prop) (correct : Prop) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «samuel-(prophet)» = true) ∧
    (reading «rabbi-yochanan-b-napacha» dead correct → meeting dead met → correct → ¬met) := by
  refine ⟨by decide, ?_⟩
  unfold reading meeting at *
  grind

theorem silenceOfNonmeeting (dead : Prop) (met : Prop) (correct : Prop) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «samuel-(prophet)» = true) ∧
    (¬met → ¬correct → meeting dead met ∧ reading «rabbi-yochanan-b-napacha» True correct ∧ reading «rabbi-yochanan-b-napacha» False correct) := by
  refine ⟨by decide, ?_⟩
  unfold reading meeting at *
  grind

end Talmud.MissedMeeting
