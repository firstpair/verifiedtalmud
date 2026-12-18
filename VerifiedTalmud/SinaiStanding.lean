import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SinaiStanding
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 3:3:13.
MODELING: Compare the students’ ordinary four-cubit rule with Yannai’s exceptional standing as soon as Judah is seen. Assume visibility in both applications. -/

def standard (distance : Nat) (visible : Prop) := visible ∧ distance≤4

def exception (p : Person) (visible : Prop) := p=«rabbi-yannai» ∧ visible

def attribution13 : List String := ["חִזְקִיָּה", "בְּרִיבִי", "מִן", "דַּהֲוָה", "לָעֵי", "בְּאוֹרַיְתָא", "כָּל", "צוֹרְכֵיהּ", "הֲוָה", "אֲזִיל", "וִיתִיב", "לֵיהּ", "קוֹמֵי", "בֵּית", "וַועֲדָא", "בְּגִין", "מֵיחְמֵי", "סַבִּין", "וּמֵיקָם", "לֵיהּ", "מִן", "קוֹמֵיהוֹן.", "יְהוּדָה", "בַּר", "חִיָיה", "הֲוָה", "יְלִיף", "סְלִיק", "וּשְׁאִיל", "בִּשְׁלָמֵיהּ", "דְּרִבִּי", "יַנַּאי", "חָמוּהּ", "מֵעֶרֶב", "שַׁבָּת", "לְעֶרֶב", "שַׁבָּת.", "וַהֲוָה", "יְתִיב", "לֵיהּ", "עַל", "אָתָר", "תִּלִּי", "בְּגִין", "מֵיחְמִינֵיהּ", "וּמֵקִים", "לֵיהּ", "מִן", "קוֹמוֹי.", "אָמְרִין", "לֵיהּ", "תַּלְמִידוֹי.", "לֹא", "כֵן", "אַלְפָּן", "רִבִּי.", "לְזָקֵן", "אַרְבַּע", "אַמּוֹת.", "אָמַר", "לוֹן", "אֵין", "יְשִׁיבָה", "לִפְנֵי", "סִינַי.", "חַד", "זְמָן", "עֲנִי", "מַסִּיק.", "אָמַר", "לֵית", "אֶיפְשַׁר", "דִּיהוּדָה", "בְּרִי", "מְשַׁנֶּי", "מִנְהָגֵיהּ.", "אָמַר", "לֵית", "אֶיפְשַׁר", "דְּלָא", "יְגִיעוּן", "יִיסוּרִין", "בְּהַהוּא", "גוּפָא", "צַדִּיקָא.", "מִסְתַּבְּרָא", "שֶׁאֵין", "לָנוּ", "יְהוּדָה", "בְּרִיבִי."]

def participant (p : Person) : Bool :=
  if p = «hizqiah-the-great» then decide ((attribution13.drop 0).take 2 = ["חִזְקִיָּה", "בְּרִיבִי"]) else
  if p = «yehudah-b-hiyya» then decide ((attribution13.drop 22).take 3 = ["יְהוּדָה", "בַּר", "חִיָיה"]) else
  false

theorem standEarlier (distance : Nat) (visible : Prop) : (participant «hizqiah-the-great» = true ∧
     participant «yehudah-b-hiyya» = true) ∧
    (exception «rabbi-yannai» visible ∧ ¬standard distance visible ↔ visible ∧ 4<distance) := by
  refine ⟨by decide, ?_⟩
  unfold standard exception at *
  grind

theorem approachMargin (distance : Nat) (visible : Prop) : (participant «hizqiah-the-great» = true ∧
     participant «yehudah-b-hiyya» = true) ∧
    (exception «rabbi-yannai» visible → ∀ n : Nat, standard (distance-n) visible ↔ distance-4≤n) := by
  refine ⟨by decide, ?_⟩
  unfold standard exception at *
  grind

end Talmud.SinaiStanding
