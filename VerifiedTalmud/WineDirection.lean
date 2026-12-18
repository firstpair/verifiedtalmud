import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WineDirection
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 1:1:5.
MODELING: Restrict to transfers across the wine and vinegar pair. Only the father’s report supplies retrospective validity here. This concerns terumah, with no inference about kilayim. -/

def initial (p : Person) (wineFirst : Prop) :=
  p = «rabbi-yose-b-chalafta» ∧ wineFirst
def stands (reporter authority : Person) (first : Prop) :=
  reporter = «rabbi-yishmael-b-yose» ∧
  (initial authority first ∨ (authority = «rabbi-yose-b-chalafta» ∧ ¬first))

def attribution5 : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "בָּעָא", "קוֹמֵי", "רִבִּי", "יִרְמְיָה", "מַתְנִיתִין", "דְּרִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי.", "דְּתַנֵּי", "רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי", "אוֹמֵר", "מִשּׁוּם", "אָבִיו", "תּוֹרְמִין", "מִן", "הַיַּיִן", "עַל", "הַחוֹמֶץ", "אֲבָל", "לֹא", "מִן", "הַחוֹמֶץ", "עַל", "הַיַּיִן.", "עָבַר", "וְתָרַם", "תְּרוּמָתוֹ", "תְרוּמָה.", "רִבִּי", "אוֹמֵר", "הַיַיִן", "וְהַחוֹמֶץ", "שְׁנֵי", "מִינִין", "הֵן", "אֵין", "תּוֹרְמִין", "וְלֹא", "מְעַשְּׂרִין", "מִזֶּה", "עַל", "זֶה.", "וַהֲוָה", "מִסְתַּכֵּל", "בֵּיהּ.", "אָמַר", "לֵיהּ", "מַה", "אַתְּ", "מִסְתַּכֵּל", "בִּי.", "הֲבֵא", "לָךְ", "רְצוּעָה", "בְּכָאן.", "תַּמָּן", "לְמַעְשְׂרוֹת", "וְכָאן", "לְכִלְאַיִם.", "אָמַר", "רִבִּי", "יוֹנָה", "הָא", "כֵן", "הֲוָה", "צָרִיךְ", "מִסְתַּכֵּל", "בֵּיהּ", "כַּד", "הֲווֹן", "רַבָּנִין", "קַדְמָאֵיי", "בָּעוּן", "מְקַיְימָא", "הָדָא", "מִילְתָא", "הֲווֹן", "מְקַיְימִין", "לָהּ", "תַּמָּן", "לְמַעְשְׂרוֹת", "וְכָאן", "לְכִלְאַיִם."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-zavdi» then decide ((attribution5.drop 0).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution5.drop 6).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-yonah» then decide ((attribution5.drop 68).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem gap (w : Prop) :
    (participant «rabbi-yaakov-b-zavdi» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yonah» = true) ∧
    ((stands «rabbi-yishmael-b-yose» «rabbi-yose-b-chalafta» w ∧
    ¬initial «rabbi-yose-b-chalafta» w) ↔ ¬w) := by
  refine ⟨by decide, ?_⟩
  unfold stands initial
  grind

theorem agreement (w : Prop) :
    (participant «rabbi-yaakov-b-zavdi» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yonah» = true) ∧
    ((initial «rabbi-yose-b-chalafta» w ↔ initial rabi w) ↔ ¬w) := by
  refine ⟨by decide, ?_⟩
  have h : rabi ≠ «rabbi-yose-b-chalafta» := by decide
  unfold initial
  grind

end Talmud.WineDirection
