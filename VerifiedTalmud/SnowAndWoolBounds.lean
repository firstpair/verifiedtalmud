import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 9:3:7. Rabbi Eliezer and Rabbi Yehoshua compare the snow image to different spans of years and use wool beyond them.
MODEL: Use symbolic bounds for the heaven-earth and patriarchal spans without assigning values or ordering.
-/
namespace Talmud.SnowAndWoolBounds
open Catalog

def test (v : Person) (h p s : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ s≤h ∨ v=«rabbi-yehoshua-b-hananyah» ∧ s≤p

def attribution7 : List String := ["כְּתִיב", "לְכוּ", "נָא", "וְנִוָּכְחָה", "יֹאמַר", "יְי", "וגו׳.", "תַּנֵּי.", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר.", "אִם", "יִהְיוּ", "חֲטָאֵיכֶם", "כַּשָּׁנִים", "וגו׳.", "כַּשָּׁנִים", "שֶׁבֵּין", "שָׁמַיִם", "לָאָרֶץ.", "כַּשֶּׁלֶג", "יַלְבִּינוּ.", "יֶתֶר", "מִיכֵּן", "כַּצֶּמֶר", "יִהְיוּ.", "רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר.", "אִם", "יִהְיוּ", "חֲטָאֵיכֶם", "כַּשָּׁנִים.", "כִּשְׁנֵי", "אָבוֹת.", "כַּשֶּׁלֶג", "יַלְבִּינוּ.", "יֶותֶר", "מִיכֵּן", "כַּצֶּמֶר", "יִהְיוּ.", "אָמַר", "רִבִּי", "יוּדָן", "בַּר", "פָּזִי.", "אִם", "יִהְיוּ", "חֲטָאֵיכֶם", "כַּשָּׁנִים", "כַּשֶּׁלֶג", "יַלְבִּינוּ.", "בָרִאשׁוֹן.", "וְאִם", "יַאְדִּימוּ", "כַתּוֹלָע", "כַּצֶּמֶר", "יִהְיוּ.", "בַּשֵּׁינִי.", "וְרַבָּנִן", "אָמְרֵי.", "אִם", "יִהְיוּ", "חַטָּאָיו", "שֶׁלְּאָדָם", "כְּפִי", "שָׁנָיו.", "כַּשֶּׁלֶג", "יַלְבִּינוּ.", "יֶתֶר", "מִיכֵּן", "כַּצֶּמֶר", "יִהְיוּ.", "אָמַר", "רִבִּי", "יוּדָן", "עַנְתֹדְרַיָיא.", "בְּשָׁעָה", "שֶׁעֲווֹנוֹת", "קַלִּין", "כַּשֶּׁלֶג", "יַלְבִּינוּ.", "בְּשָׁעָה", "שֶׁהֵן", "כְּבֵידִין", "כַּצֶּמֶר", "יִהְיוּ."]

def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((attribution7.drop 1).take 3 = ["לְכוּ", "נָא", "וְנִוָּכְחָה"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution7.drop 42).take 4 = ["רִבִּי", "יוּדָן", "בַּר", "פָּזִי."]) else
  if p = «rebbi-yudan-antordiyya» then decide ((attribution7.drop 74).take 3 = ["רִבִּי", "יוּדָן", "עַנְתֹדְרַיָיא."]) else
  false

theorem criterion (h p s : Nat) :
    (participant «isaiah» = true ∧
     participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rebbi-yudan-antordiyya» = true) ∧
    (test «rabbi-eliezer-b-hyrcanus» h p s ∧ ¬test «rabbi-yehoshua-b-hananyah» h p s ↔ p<s ∧ s≤h) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (h p : Nat) :
    (participant «isaiah» = true ∧
     participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rebbi-yudan-antordiyya» = true) ∧
    ((∀ s, test «rabbi-eliezer-b-hyrcanus» h p s → test «rabbi-yehoshua-b-hananyah» h p s) ↔ h≤p) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro k
    have r := k h
    simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at r <;> omega
  · intro k s
    simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] <;> omega

end Talmud.SnowAndWoolBounds
