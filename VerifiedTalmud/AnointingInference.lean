import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AnointingInference
open Catalog
set_option autoImplicit false

def text (p : Person) (a d : Prop) := p=«rebbi-abba-mari» ∧ (¬a → ¬d)

def attribution6 : List String := ["בְּסִיכָה.", "כְּהָדָא", "דְתַנֵּי.", "בַּשַּׁבָּת", "בֵּין", "סִיכָה", "שֶׁהִיא", "שֶׁלְתַּעֲנוֹג", "בֵּין", "סִיכָה", "שֶׁאֵינָהּ", "שֶׁלְתַּעֲנוֹג", "מוּתָּר.", "בְּיוֹם", "הַכִּיפּוּרִים", "בֵּין", "סִיכָה", "שֶׁהִיא", "שֶׁלְתַּעֲנוֹג", "בֵּין", "סִיכָה", "שֶׁאֵינָהּ", "שֶׁלְתַּעֲנוֹג", "אָסוּר.", "בְּתִשְׁעָה", "בְאַב", "וּבְתַעֲנִית", "צִיבּוּר", "סִיכָה", "שֶׁהִיא", "שֶׁלְתַּעֲנוֹג", "אָסוּר.", "שֶׁאֵינָהּ", "שֶׁלְתַּעֲנוֹג", "מוּתָּר.", "וְהָא", "תַּנֵּי.", "שָׁוַות", "סִיכָה", "לִשְׁתִיָיה", "לְאִיסּוּר", "וּלְתַשְׁלוּמִין", "אֲבָל", "לֹא", "לָעוֹנֵשׁ.", "בְּיוֹם", "הַכִּיפּוּרִים", "לְאִיסּוּר", "אֲבָל", "לֹא", "לָעוֹנֵשׁ.", "וְהָא", "תַנֵּי.", "לֹא", "יְחַלְּלוּ.", "לָרַבּוֹת", "אֶת", "הַסָּךְ", "וְאֶת", "הַשּׁוֹתֶה.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "לֵית", "כָּאן", "סָךְ.", "אָמַר", "רִבִּי", "אַבָּמָרִי.", "אִין", "לֵית", "כָּאן", "סָךְ", "לֵית", "כָּאן", "שׁוֹתֶה.", "דִּלֹֹֹכֵן", "דָּבָר", "שֶׁהוּא", "בָא", "מַחְמַת", "שְׁנֵי", "לָאוִין", "מִצְטָרֵף."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution6.drop 61).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem reading (a d : Prop) (h : text «rebbi-abba-mari» a d) (x : d) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    (a ∧ ¬text «rebbi-abba-mari» False d) := by
  refine ⟨by decide, ?_⟩
  unfold text at *
  grind

theorem deletion (d : Prop) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    ((text «rebbi-abba-mari» True d ∧ ¬text «rebbi-abba-mari» False d) ↔ d) := by
  refine ⟨by decide, ?_⟩
  unfold text at *
  grind

end Talmud.AnointingInference
