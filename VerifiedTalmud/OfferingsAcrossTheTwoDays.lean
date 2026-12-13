import VerifiedTalmud.Catalog
/-! 15:3:1. The two teachings about the sacrificial portions differ only in the direction from Shabbat to Yom Kippur. Both reject the reverse direction. Given the two teachers in the Mishnah, a permission identifies both Rabbi Yishmael and the direction, while a refusal need not identify either. -/
namespace Talmud.OfferingsAcrossTheTwoDays
open Catalog

def words : List String := ["משנה:", "מְקַפְּלִין", "אֶת", "הַכֵּלִים", "אֲפִילוּ", "אַרְבָּעָה", "וַחֲמִשָּׁה", "פְעָמִים", "וּמַצִּיעִין", "אֶת", "הַמִּיטּוֹת", "מִלֵּילֵי", "שַׁבָּת", "לַשַּׁבָּת", "אֲבָל", "לֹא", "מִשַּׁבָּת", "לְמוֹצָאֵי", "שַׁבָּת.", "רִבִּי", "יִשְׁמָעֵאל", "אוֹמֵר", "מְקַפְּלִין", "אֶת", "הַכֵּלִים", "וּמַצִּיעִין", "אֶת", "הַמִּיטּוֹת", "מִיּוֹם", "הַכִּפּוּרִים", "לַשַּׁבָּת.", "חֶלְבֵי", "שַׁבָּת", "קְרֵיבִין", "לְיוֹם", "הַכִּפּוּרִים", "אֲבָל", "לֹא", "שֶׁל", "יוֹם", "הַכִּפּוּרִים", "קְרֵיבִין", "בַּשַּׁבָּת.", "רִבִּי", "עֲקִיבָה", "אוֹמֵר", "לֹא", "שֶׁל", "שַׁבָּת", "קְרֵיבִין", "לְיוֹם", "הַכִּפּוּרִים", "וְלֹא", "שֶׁל", "יוֹם", "הַכִּפּוּרִים", "קְרֵיבִין", "לַשַּׁבָּת:"]

def allowed (p : Person) (fromShabbat : Bool) := decide (p = «rabbi-yishmael-b-elisha») && fromShabbat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 19).take 2 = ["רִבִּי", "יִשְׁמָעֵאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 43).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 12 = ["חֶלְבֵי", "שַׁבָּת", "קְרֵיבִין", "לְיוֹם", "הַכִּפּוּרִים", "אֲבָל", "לֹא", "שֶׁל", "יוֹם", "הַכִּפּוּרִים", "קְרֵיבִין", "בַּשַּׁבָּת."] ∧
     (words.drop 43).take 15 = ["רִבִּי", "עֲקִיבָה", "אוֹמֵר", "לֹא", "שֶׁל", "שַׁבָּת", "קְרֵיבִין", "לְיוֹם", "הַכִּפּוּרִים", "וְלֹא", "שֶׁל", "יוֹם", "הַכִּפּוּרִים", "קְרֵיבִין", "לַשַּׁבָּת:"]) ∧
    (allowed «rabbi-yishmael-b-elisha» d ≠ allowed «rabbi-akiva» d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Person) (d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 5 = ["חֶלְבֵי", "שַׁבָּת", "קְרֵיבִין", "לְיוֹם", "הַכִּפּוּרִים"] ∧
     (words.drop 46).take 6 = ["לֹא", "שֶׁל", "שַׁבָּת", "קְרֵיבִין", "לְיוֹם", "הַכִּפּוּרִים"]) ∧
    ((p = «rabbi-akiva» ∨ p = «rabbi-yishmael-b-elisha») → (allowed p d = true ↔ p = «rabbi-yishmael-b-elisha» ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) <;> cases d <;> decide

end Talmud.OfferingsAcrossTheTwoDays
