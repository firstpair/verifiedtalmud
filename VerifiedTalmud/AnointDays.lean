import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AnointDays
open Catalog
set_option autoImplicit false

def days (f s y a : Prop) := (s ∧ ¬y ∧ (a ↔ ¬f))

def attribution6 : List String := ["בְּסִיכָה.", "כְּהָדָא", "דְתַנֵּי.", "בַּשַּׁבָּת", "בֵּין", "סִיכָה", "שֶׁהִיא", "שֶׁלְתַּעֲנוֹג", "בֵּין", "סִיכָה", "שֶׁאֵינָהּ", "שֶׁלְתַּעֲנוֹג", "מוּתָּר.", "בְּיוֹם", "הַכִּיפּוּרִים", "בֵּין", "סִיכָה", "שֶׁהִיא", "שֶׁלְתַּעֲנוֹג", "בֵּין", "סִיכָה", "שֶׁאֵינָהּ", "שֶׁלְתַּעֲנוֹג", "אָסוּר.", "בְּתִשְׁעָה", "בְאַב", "וּבְתַעֲנִית", "צִיבּוּר", "סִיכָה", "שֶׁהִיא", "שֶׁלְתַּעֲנוֹג", "אָסוּר.", "שֶׁאֵינָהּ", "שֶׁלְתַּעֲנוֹג", "מוּתָּר.", "וְהָא", "תַּנֵּי.", "שָׁוַות", "סִיכָה", "לִשְׁתִיָיה", "לְאִיסּוּר", "וּלְתַשְׁלוּמִין.", "אֲבָל", "לֹא", "לָעוֹנֵשׁ.", "בְּיוֹם", "הַכִּיפּוּרִים", "לְאִיסּוּר.", "אֲבָל", "לֹא", "לָעוֹנֵשׁ.", "וְהָא", "תַנֵּי.", "וְלֹא", "יְחַלְּלוּ.", "לָהָבִיא", "אֶת", "הַסָּךְ", "וְאֶת", "הַשּׁוֹתֶה.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "לֵית", "כָּאן", "סָךְ.", "אָמַר", "רִבִּי", "אַבָּמָרִי.", "אִין", "לֵית", "כָּאן", "סָךְ.", "לֵית", "כָּאן", "שׁוֹתֶה.", "דִּלֹ", "כֵן", "דָּבָר", "שֶׁהוּא", "בָא", "מִשְׁנֵי", "לָוִוין", "מִצְטָרֵף."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution6.drop 61).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rebbi-abba-mari» then decide ((attribution6.drop 67).take 2 = ["רִבִּי", "אַבָּמָרִי."]) else
  false

theorem intermediate (f s y a : Prop) (x : days f s y a) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-abba-mari» = true) ∧
    (((a ↔ s) ↔ ¬f) ∧ ((a ↔ y) ↔ f)) := by
  refine ⟨by decide, ?_⟩
  unfold days at *
  grind

theorem purpose (f s y a : Prop) (x : days f s y a) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-abba-mari» = true) ∧
    (days (¬f) s y (¬a) ∧ ¬days (¬f) s y a) := by
  refine ⟨by decide, ?_⟩
  unfold days at *
  grind

end Talmud.AnointDays
