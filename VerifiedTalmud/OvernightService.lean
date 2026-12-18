import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OvernightService
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 2:1:12.
MODELING: Night to day only. Compare Rabbi’s need to renew with Elazar ben Shimon’s continuity during service. Do not decide the parenthesized day-to-night variant. -/

def duty (p : Person) (newDay : Prop) (renewed : Prop) := p=rabi ∧ (newDay → renewed)

def exception (p : Person) (newDay : Prop) (working : Prop) (renewed : Prop) := p=«rabbi-elazar-b-shimon» ∧ (newDay ∧ ¬working → renewed)

def attribution12 : List String := ["רִבִּי", "יוֹחָנָן", "פָתַר", "מַתְנִיתָה.", "קִידֵּשׁ", "יָדָיו", "וְרַגְלָיו", "בַּיּוֹם", "(אֵינוֹ)", "צָרִיךְ", "לְקַדְּשָׁן", "בַּלַּיְלָה", "בֵּין", "בִּתְחִילַּת", "עֲבוֹדוֹת", "בֵּין", "בִּשְׁיֵרֵי", "עֲבוֹדוֹת.", "אֲבָל", "בַּלַּיְלָה", "צָרִיךְ", "לְקַדְּשָׁן", "בַּיּוֹם.", "דִּבְרֵי", "רִבִּי.", "רִבִּי", "לָעְזָר", "בֵּירִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "אֲפִילוּ", "עָסוּק", "בָּעֲבוֹדָה", "[כָּל", "שְׁלֹשָׁה]", "אֵינוֹ", "צָרִיךְ", "לְקַדֵּשׁ", "יָדָיו", "וְרַגְלָיו.", "שֶׁאֵין", "הַלִּינָּה", "פוֹסֶלֶת", "בַּיָּדַיִם", "בֵּין", "בִּתְחִילַּת", "עֲבוֹדוֹת", "בֵּין", "בִּשְׁיֵרֵי", "עֲבוֹדוֹת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution12.drop 0).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem practicalContrast (newDay : Prop) (working : Prop) (renewed : Prop) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    (exception «rabbi-elazar-b-shimon» newDay working renewed ∧ ¬duty rabi newDay renewed ↔ newDay ∧ working ∧ ¬renewed) := by
  refine ⟨by decide, ?_⟩
  unfold duty exception at *
  grind

theorem continuingRestriction (newDay : Prop) (working : Prop) (renewed : Prop) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    (duty rabi newDay renewed → exception «rabbi-elazar-b-shimon» newDay working renewed) := by
  refine ⟨by decide, ?_⟩
  unfold duty exception at *
  grind

end Talmud.OvernightService
