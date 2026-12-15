import VerifiedTalmud.Catalog
/-! 1:1:1. Wheat, barley, spelt, foxtail and oats, one each: five. The flags mark that the grain took root before the ‘omer and that the ‘omer was brought. With both, this ‘omer permits it; otherwise it waits for the next ‘omer. -/
namespace Talmud.FiveGrainsSubjectToChallah
open Catalog

def words : List String := ["משנה:", "חֲמִשָּׁה", "דְּבָרִים", "חַיָיבִין", "בַּחַלָּה", "הַחִיטִּים", "וְהַשְּׂעוֹרִין", "וְהַכּוּסְמִין", "וְשִׁיבּוֹלֶת", "שׁוּעָל", "וְהַשִּׁיפוֹן", "הֲרֵי", "אֵלּוּ", "חַיָיבִין", "בַּחַלָּה.", "וּמִצְטָרְפִין", "זֶה", "עִם", "זֶה", "וַאֲסוּרִין", "בֶּחָדָשׁ", "לִפְנֵי", "הַפֶּסַח", "וּמִלִּקְצוֹר", "לִפְנֵי", "הָעוֹמֶר.", "וְאִם", "הִשְׁרִישׁוּ", "קוֹדֶם", "לָעוֹמֶר", "הָעוֹמֶר", "מַתִּירָן", "וְאִם", "לָאו", "אֲסוּרִין", "עַד", "שֶׁיָּבוֹא", "הָעוֹמֶר", "הַבָּא."]

abbrev challahGrains (wheat barley spelt foxtail oats : Nat) : Nat := wheat + barley + spelt + foxtail + oats
abbrev permittedByOmer (rootedBefore omerBrought : Bool) : Bool := rootedBefore && omerBrought

theorem textualCase (a b c d e : Nat) :
    ((words.drop 1).take 4 = ["חֲמִשָּׁה", "דְּבָרִים", "חַיָיבִין", "בַּחַלָּה"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → challahGrains a b c d e = 5) := by
  refine ⟨by decide, ?_⟩
  unfold challahGrains
  omega

theorem consequence (r o : Bool) :
    ((words.drop 26).take 6 = ["וְאִם", "הִשְׁרִישׁוּ", "קוֹדֶם", "לָעוֹמֶר", "הָעוֹמֶר", "מַתִּירָן"]) ∧
    (permittedByOmer r o = true ↔ r = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

end Talmud.FiveGrainsSubjectToChallah
