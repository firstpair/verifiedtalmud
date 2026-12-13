import VerifiedTalmud.Catalog
/-! 13:1:11. Excluding the brother who made the declaration leaves one other in the first reconstruction and four in the report transmitted by Rabbi Hila. These counts do not by themselves settle eligibility. Both proposals have room for a brother distinct from the declarant. The precise numerical condition for that possibility is at least two brothers. -/
namespace Talmud.TwoOrFiveBrothersInTheRefusal
open Catalog

def words : List String := ["רַב", "הַמְנוּנָא", "בְשֵׁם", "אַסִּי.", "בִּיבָמָה", "שֶׁנָּפְלָה", "לִפְנֵי", "שְׁנֵי", "יַבְּמִין", "הִיא", "מַתְנִיתָא.", "וְעָשָׂה", "בָהּ", "אֶחָד", "מֵהֶן", "מַאֲמָר", "תְּמֵאֵן", "בְּמַאֲמָרוֹ", "וְתִינָּשֵׂא", "לַשּׁוּק.", "וּתְמֵאֵן", "בְּמַאֲמָרוֹ", "וְתִינָּשֵׂא", "לְאָחִיו.", "תִּיפְתָּר", "בְּאוֹמֶרֶת.", "אֵי", "אֶיפְשִׁי", "בָךְ.", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹסִינָא", "בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "בִּיבָמָה", "שֶׁנָּפְלָה", "לִפְנֵי", "חֲמִשָּׁה", "יַבְּמִין", "הִיא", "מַתְנִיתָא.", "עָשָׂה", "בָהּ", "אֶחָד", "מֵהֶן", "מַאֲמָר", "תְּמֵאֵן", "לְמַאֲמָרוֹ", "וְתִינָּשֵׂא", "לְאָחִיו.", "וּתְמֵאֵן", "בְּמַאֲמָרוֹ", "וְתִינָּשֵׂא", "לַשּׁוּק.", "תִּיפְתָּר", "בְּשֶׁהִשִּׂיאָהּ", "אָבִיהָ", "וְהֵן", "נִישּׂוּאֵי", "תוֹרָה."]

def others (brothers : Nat) := brothers - 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 29).take 2 = ["רִבִּי", "הִילָא"]) else
  false

theorem textualCase (b : Nat) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 6).take 3 = ["לִפְנֵי", "שְׁנֵי", "יַבְּמִין"] ∧
     (words.drop 41).take 3 = ["לִפְנֵי", "חֲמִשָּׁה", "יַבְּמִין"]) ∧
    ((b = 2 ∨ b = 5) ↔ (others b = 1 ∨ others b = 4)) := by
  refine ⟨by decide, ?_⟩
  unfold others
  omega

theorem consequence (b : Nat) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 46).take 9 = ["עָשָׂה", "בָהּ", "אֶחָד", "מֵהֶן", "מַאֲמָר", "תְּמֵאֵן", "לְמַאֲמָרוֹ", "וְתִינָּשֵׂא", "לְאָחִיו."]) ∧
    (0 < others b ↔ 2 ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold others
  omega

end Talmud.TwoOrFiveBrothersInTheRefusal
