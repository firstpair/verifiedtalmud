import VerifiedTalmud.Catalog
/-! 3:1:10. The discussion associates Symmachos with the requirement concerning personal utensils. Compare a food-only test with one that also requires that his utensils can be there. In the subsequent discussion of access, use a common subdivision for the opening and the handbreadth. The condition is strict. It says nothing here about openings in unrelated cases. -/
namespace Talmud.TheConditionOnPersonalVessels
open Catalog

def words : List String := ["מַתְנִיתָא", "דְבֵית", "שַׁמַּי.", "דְּבֵית", "שַׁמַּי", "אָמְרִין.", "אֵין", "מְעָרְבִין", "לְאָדָם", "אֶלָּא", "אִם", "כֵּן", "הָיוּ", "כְלֵי", "תַשְׁמִישׁוֹ", "שָׁם.", "סוּמַכוּס", "כְּבֵית", "שַׁמַּי.", "דְּתַנִּינָן.", "סוּמַכוּס", "אוֹמֵר.", "אַף", "בַּחוּלִין", "לַכֹּהֵן", "בְּבֵית", "הַפְּרַס.", "מֵעַתָּה", "אֲפִילוּ", "בֵין", "הַקְּבָרוֹת.", "רָאוּי", "הוּא", "לַעֲבוֹר", "עַל", "הַשְּׁבוּת", "וְלוֹכַל.", "שֶׁכֵּן", "הוּא", "רָאוּי", "לִיכָּנֵס", "בְּשִׁידָּה", "תֵיבָה", "וּמִגְדָּל", "וְלַעֲשׂוֹת", "לוֹ", "חוֹר", "פָּחוּת", "מִטֶּפַח", "וְלִתְחוֹב", "בְּכושׁ", "וּבְקִיסֵּם", "וְלֶאֱכוֹל."]

abbrev test1044 (vessels food : Bool) := vessels && food
abbrev opening1044 (width hand : Nat) := width < hand

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 16).take 1 = ["סוּמַכוּס"]) else
  false

theorem textualCase (v f : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 6).take 10 = ["אֵין", "מְעָרְבִין", "לְאָדָם", "אֶלָּא", "אִם", "כֵּן", "הָיוּ", "כְלֵי", "תַשְׁמִישׁוֹ", "שָׁם."] ∧
     (words.drop 16).take 3 = ["סוּמַכוּס", "כְּבֵית", "שַׁמַּי."]) ∧
    (test1044 v f ≠ f ↔ f = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases f <;> decide

theorem consequence (w h : Nat) :
    (inPassage «sumkhos» = true ∧
     (words.drop 44).take 5 = ["וְלַעֲשׂוֹת", "לוֹ", "חוֹר", "פָּחוּת", "מִטֶּפַח"] ∧
     (words.drop 52).take 1 = ["וְלֶאֱכוֹל."]) ∧
    (opening1044 w h ↔ w + 1 ≤ h) := by
  refine ⟨by decide, ?_⟩
  unfold opening1044
  omega

end Talmud.TheConditionOnPersonalVessels
