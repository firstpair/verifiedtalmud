import VerifiedTalmud.Catalog
/-! 2:5:2. A hin itself is wholesale. The first flag selects volume in whole hin units instead of price in whole nummus units. A nummus itself is retail. For whole units the two comparisons differ only at one. The units themselves are not interchangeable. -/
namespace Talmud.ChiyyaOnHinAndNummus
open Catalog

def words : List String := ["הלכה:", "עַל", "דַּעְתֵּיהּ", "דְּהָדֵין", "תַּנָּיָא", "נָתְנוּ", "שֵׁיעוּר", "לְיָבֵשׁ", "לֹא", "נָתְנוּ", "שֵׁיעוּר", "לְלַח.", "נָתְנוּ", "דָמִים", "לְלַח", "וְלֹא", "נָתְנוּ", "דָמִים", "לְיָבֵשׁ.", "תַּנִּי", "רִבִּי", "חִיָיא", "הִין", "מִידָּה", "גַסָּה", "מִן", "הַהִין", "וּלְמַטָּן", "מִידָּה", "דַקָּה.", "נִימָן", "מִידָּה", "דַקָּה", "מִנִּימָן", "וּלְמַעְלָן", "מִידָּה", "גַסָּה.", "עַל", "דַּעְתֵּיהּ", "דְּהָדֵין", "תַּנָּיָיא", "נָתְנוּ", "שֵׁיעוּר", "לְלַח", "וְלֹא", "נָתְנוּ", "שֵׁיעוּר", "לְיָבֵשׁ", "נָתְנוּ", "דָמִים", "לְיָבֵשׁ", "וְלֹא", "נָתְנוּ", "דָמִים", "לְלַח."]

abbrev wholesale (byVolume : Bool) (amount : Nat) := if byVolume then decide (1 ≤ amount) else decide (1 < amount)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 20).take 2 = ["רִבִּי", "חִיָיא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 22).take 8 = ["הִין", "מִידָּה", "גַסָּה", "מִן", "הַהִין", "וּלְמַטָּן", "מִידָּה", "דַקָּה."]) ∧
    (wholesale true 1 = true ∧ wholesale true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 30).take 7 = ["נִימָן", "מִידָּה", "דַקָּה", "מִנִּימָן", "וּלְמַעְלָן", "מִידָּה", "גַסָּה."]) ∧
    (wholesale true n ≠ wholesale false n ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [wholesale]; omega

end Talmud.ChiyyaOnHinAndNummus
