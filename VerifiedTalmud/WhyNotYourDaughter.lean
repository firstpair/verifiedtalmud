import VerifiedTalmud.Catalog
/-! 11:1:10. He asks why the text does not say both “your daughter” and “your daughter’s daughter”; the number counts the two prohibitions asked about. The flags say the verse mentions a woman and her daughter’s daughter together. Only such a wording would yield both statements. -/
namespace Talmud.WhyNotYourDaughter
open Catalog

def words : List String := ["רִבִּי", "חַגַּיי", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "לָמָּה", "לֵית", "אִינּוּן", "אָמְרִין.", "בִּתְּךָ", "לֹא", "תְגַלֶּה.", "בַּת", "בִּתְּךָ", "לֹא", "תְגַלֶּה.", "אָמַר", "לֵיהּ.", "אִילּוּ", "הֲוָה", "כְתִיב", "עֶרְוַת", "אִשָּׁה", "וּבַת", "בִּתָּהּ", "לֹא", "תְגַלֵּה", "הֲוִינָן", "אָמְרִין.", "בִּתְּךָ", "לֹא", "תְגַלֵּה.", "בַּת", "בִּתְּךָ", "לֹא", "תְגַלֵּה."]

abbrev wouldDerive (mentionsWoman mentionsDaughtersDaughter : Bool) : Bool := mentionsWoman && mentionsDaughtersDaughter
abbrev asked : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 0).take 3 = ["רִבִּי", "חַגַּיי", "בְּעָא"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 10).take 7 = ["בִּתְּךָ", "לֹא", "תְגַלֶּה.", "בַּת", "בִּתְּךָ", "לֹא", "תְגַלֶּה."]) ∧
    (k < asked ↔ k = 0 ∨ k = 1) := by
  refine ⟨by decide, ?_⟩
  unfold asked
  omega

theorem consequence (w g : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 19).take 9 = ["אִילּוּ", "הֲוָה", "כְתִיב", "עֶרְוַת", "אִשָּׁה", "וּבַת", "בִּתָּהּ", "לֹא", "תְגַלֵּה"]) ∧
    (wouldDerive w g = true ↔ w = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases g <;> decide

end Talmud.WhyNotYourDaughter
