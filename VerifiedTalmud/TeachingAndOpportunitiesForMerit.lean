import VerifiedTalmud.Catalog
/-! 3:13:1. Count distinct additional opportunities in disjoint groups. No numerical measure of actual merit is assumed. Use the cited enlargement of instruction in the same opportunity model. -/
namespace Talmud.TeachingAndOpportunitiesForMerit
open Catalog

def words : List String := ["משנה:", "רִבִּי", "חֲנִינָה", "בֶּן", "עֲקַשְׁיָה", "אוֹמֵר", "רָצָה", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "לְזַכּוֹת", "יִשְׂרָאֵל", "לְפִיכָךְ", "הִרְבָּה", "לָהֶם", "תּוֹרָה", "וּמִצְוֹת", "שֶׁנֶּאֱמַר", "יְיָ", "חָפֵץ", "לְמַעַן", "צִדְקוֹ", "יַגְדִּיל", "תּוֹרָה", "וְיַאְדִּיר:"]

abbrev opportunities (initial teaching commands : Nat) := initial + teaching + commands

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hananya-b-akashya» then decide ((words.drop 1).take 4 = ["רִבִּי", "חֲנִינָה", "בֶּן", "עֲקַשְׁיָה"]) else
  false

theorem textualCase (n t c : Nat) :
    (inPassage «rabbi-hananya-b-akashya» = true ∧
     (words.drop 6).take 11 = ["רָצָה", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "לְזַכּוֹת", "יִשְׂרָאֵל", "לְפִיכָךְ", "הִרְבָּה", "לָהֶם", "תּוֹרָה", "וּמִצְוֹת"]) ∧
    (n < opportunities n t c ↔ 0 < t ∨ 0 < c) := by
  refine ⟨by decide, ?_⟩
  unfold opportunities; omega

theorem consequence (n t u c : Nat) :
    (inPassage «rabbi-hananya-b-akashya» = true ∧
     (words.drop 18).take 7 = ["יְיָ", "חָפֵץ", "לְמַעַן", "צִדְקוֹ", "יַגְדִּיל", "תּוֹרָה", "וְיַאְדִּיר:"]) ∧
    (t < u → opportunities n t c < opportunities n u c) := by
  refine ⟨by decide, ?_⟩
  unfold opportunities; omega

end Talmud.TeachingAndOpportunitiesForMerit
