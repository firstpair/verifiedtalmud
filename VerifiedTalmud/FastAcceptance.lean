import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FastAcceptance
open Catalog
set_option autoImplicit false

def shortfall (a n : Nat) := (a≤n ∧ 2*a≤n)

def attribution7 : List String := ["וְשָׂרַף", "אַפּוֹסְטוֹמוֹס", "אֶת", "הַתּוֹרָה.", "אֵיכָן", "שְׂרָפָהּ.", "רִבִּי", "אָחָא", "אָמַר.", "בְּמַעֲבַרְתָּא", "דְּלוֹד.", "וְרַבָּנִן", "אָמְרֵי.", "בְּמַעֲבַרְתָּא", "דְּטַרְלוֹסָה.", "וְהֶעֱמִיד", "צֶלֶם", "בַּהֵיכָל.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "הוּעֲמַד.", "מָאן", "דְּאָמַר", "הוּעֲמַד.", "צַלְמוֹ", "שֶׁלְמְנַשֶּׁה.", "מָאן", "דְּאָמַר.", "הֶעֱמִיד.", "צַלְמוֹ", "שֶׁלְאַפּוֹסְטוֹמוֹס.", "מִפְּנֵי", "מַה", "לֹא", "קָבְעוּ", "אוֹתוֹ", "תַעֲנִית.", "חִינְנָא", "אָבוֹי", "דְבַר", "יַנְטָה", "בְשֵׁם", "רִבִּי", "בְּנָיָיה.", "שֶׁלֹּא", "קִיבְּלוּ", "רוֹב", "צִיבּוּר", "עֲלֵיהֶם.", "אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "כָּל", "מַה", "שֶׁנַּעֲשֶׂה", "בָזֶה", "חָזַר.", "וְכָל", "מַה", "שֶׁנַּעֲשֶׂה", "בָזֶה", "לֹא", "חָזַר.", "אָמַר", "רִבִּי", "לֵוִי.", "כָּתוּב", "אֲשֶׁר", "יַעֲשֶׂה", "אֹתָם", "הָאָדָם", "וָחַי", "בָּהֶם.", "וְאֵין", "מָאוֹר", "עֵינָיו", "שֶׁלְאָדָם", "חוֹזֵר", "אֶלָּא", "לְאַחַר", "אַרְבָּעִים", "יוֹם."]

def participant (p : Person) : Bool :=
  if p = «apostomos» then decide ((attribution7.drop 0).take 2 = ["וְשָׂרַף", "אַפּוֹסְטוֹמוֹס"]) else
  if p = «rav-aha» then decide ((attribution7.drop 6).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «menasseh-(king-of-judah)» then decide ((attribution7.drop 25).take 2 = ["צַלְמוֹ", "שֶׁלְמְנַשֶּׁה."]) else
  if p = «hinena-father-bar-yanta» then decide ((attribution7.drop 38).take 4 = ["חִינְנָא", "אָבוֹי", "דְבַר", "יַנְטָה"]) else
  if p = «rabbi-bannaah» then decide ((attribution7.drop 42).take 3 = ["בְשֵׁם", "רִבִּי", "בְּנָיָיה."]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution7.drop 51).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-levi» then decide ((attribution7.drop 67).take 2 = ["רִבִּי", "לֵוִי."]) else
  false

theorem switch (a n : Nat) (h : shortfall a n) : (participant «apostomos» = true ∧
     participant «rav-aha» = true ∧
     participant «menasseh-(king-of-judah)» = true ∧
     participant «hinena-father-bar-yanta» = true ∧
     participant «rabbi-bannaah» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-levi» = true) ∧
    (¬ shortfall (a+1) n ↔ n≤2*a+1) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall at *
  grind

theorem minimum (a n : Nat) (x : shortfall a n) : (participant «apostomos» = true ∧
     participant «rav-aha» = true ∧
     participant «menasseh-(king-of-judah)» = true ∧
     participant «hinena-father-bar-yanta» = true ∧
     participant «rabbi-bannaah» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-levi» = true) ∧
    (a≤n-a ∧ (shortfall a (n+1))) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall at *
  grind

end Talmud.FastAcceptance
