import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LaodiceaDelay
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:1:7.
MODELING: Zeira asks which of two reasons explains waiting. Yitzhak bar Nahman specifies the night rule. No resolution of the last question about all converts. -/

def possible (p : Person) (waitNight : Prop) (honor : Prop) (nightBar : Prop) := p=«rav-zera» ∧ (waitNight ↔ honor ∨ nightBar)

def reply (p : Person) (nightBar : Prop) := p=«rabbi-yitzhak-b-nahman» ∧ nightBar

def attribution7 : List String := ["וְאָמַר", "רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "הָיָה", "בְּלָדוֹקֵיָא.", "וַהֲוָה", "תַמָּן", "רִבִּי", "יוּדָן", "נְשִׂיָיא.", "בְּעָא", "מִיקְרוֹץ.", "אָמַר", "לֵיהּ.", "הַמְתֵּן", "וְאָנוּ", "מַטְבִּילִין", "אֶת", "הַגִּיּוֹרֶת", "הַזּוֹ", "לְמָחָר.", "רִבִּי", "זֵירָא", "שָׁאַל", "לְרִבִּי", "יִצְחָק", "בַּר", "נַחְמָן.", "לָמָּה.", "מִפְּנֵי", "כְבוֹד", "הַזָּקֵן", "אוֹ", "מִשּׁוּם", "שֶׁאֵין", "מַטְבִּילִין", "אֶת", "הַגִּיּוֹרֶת", "בַּלָּיְלָה.", "אָמַר", "לֵיהּ.", "מִשּׁוּם", "שֶׁאֵין", "מַטְבִּילִין", "אֶת", "הַגִּיּוֹרֶת", "בַּלָּיְלָה.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "דְרִבִּי", "יוֹסֵי.", "מַהוּ", "לְהַטְבִּיל", "אֶת", "הַגֵּרִים", "בַּלָּיְלָה.", "וְלֹא", "הוֹדוּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution7.drop 5).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-yehudah-nesia-(ii)» then decide ((attribution7.drop 13).take 3 = ["רִבִּי", "יוּדָן", "נְשִׂיָיא."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution7.drop 56).take 2 = ["דְרִבִּי", "יוֹסֵי."]) else
  false

theorem observationAmbiguous (waitNight : Prop) : (participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-yehudah-nesia-(ii)» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (waitNight → possible «rav-zera» waitNight True False ∧ possible «rav-zera» waitNight False True) := by
  refine ⟨by decide, ?_⟩
  unfold possible at *
  grind

theorem robustDelay (waitNight : Prop) (honor : Prop) (nightBar : Prop) : (participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-yehudah-nesia-(ii)» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (reply «rabbi-yitzhak-b-nahman» nightBar → possible «rav-zera» waitNight honor nightBar → waitNight ∧ possible «rav-zera» waitNight False nightBar) := by
  refine ⟨by decide, ?_⟩
  unfold possible reply at *
  grind

end Talmud.LaodiceaDelay
