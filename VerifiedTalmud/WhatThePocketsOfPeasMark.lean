import VerifiedTalmud.Catalog
/-! 2:5:5. Read pockets as pods in Eleazar’s test for large peas in paragraph 1. Compare Simeon’s rooting test. Model dates as whole days with nonnegative lag. The Eleazar link uses the conventional tannaitic identification provisionally. Keep rooting and the New Year boundary fixed. Require pod formation strictly before New Year for the earlier assignment. -/
namespace Talmud.WhatThePocketsOfPeasMark
open Catalog

def words : List String := ["מַהוּ", "תִּרְמְילוּ", "עָבְדוֹן", "קַנֻקִולִין."]

def context2s5p1 : List String := ["משנה:", "הָאוֹרֶז", "וְהַדּוֹחָן", "וְהַפְּרָגִין", "וְהַשּׁוּמְשְׁמִין", "שֶׁהִשְׁרִישׁוּ", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "מִתְעַשְּׂרִין", "לְשֶׁעָבָר", "וּמוּתָּרִין", "בַּשְּׁבִיעִית.", "וְאִם", "לָאו", "אֲסוּרִין", "בַּשְּׁבִיעִית", "וּמִתְעַשְּׂרִין", "לַֹשָּׁנָה", "הַבָּאָה.", "רִבִּי", "שִׁמְעוֹן", "שְׁזוּרִי", "אוֹמֵר", "פּוּל", "הַמִּצְרִי", "שֶׁזְּרָעוֹ", "לְזֶרַע", "בַּתְּחִילָּה", "כְּיוֹצֵא", "בָהֶן.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "אֲפוּנִין", "הַגַּמַּלּוֹנִים", "כְּיוֹצֵא", "בָהֶן.", "רִבִּי", "לָעְזָר", "אוֹמֵר", "אֲפוּנִים", "הַגַּמְלוֹנִים", "שֶׁתִּירְמְלוּ", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה."]
abbrev earlier1817 (root lag year : Nat) := root + lag < year
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context2s5p1.drop 31).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((context2s5p1.drop 38).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem textualCase (r d y : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 4 = ["מַהוּ", "תִּרְמְילוּ", "עָבְדוֹן", "קַנֻקִולִין."]) ∧
    ((r < y ∧ ¬ earlier1817 r d y) ↔ 0 < y-r ∧ y-r ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold earlier1817; omega

theorem consequence (r d y : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 4 = ["מַהוּ", "תִּרְמְילוּ", "עָבְדוֹן", "קַנֻקִולִין."]) ∧
    ((earlier1817 r d y ∧ ¬ earlier1817 r (d+1) y) ↔ y = r+d+1) := by
  refine ⟨by decide, ?_⟩
  unfold earlier1817; omega

end Talmud.WhatThePocketsOfPeasMark
