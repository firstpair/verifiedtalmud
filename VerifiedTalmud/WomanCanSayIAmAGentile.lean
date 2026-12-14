import VerifiedTalmud.Catalog
/-! 2:1:7. The first flag marks a strong woman, the second one who can pass as a Gentile. He explains it of a strong woman. The flags are as above. Even a weak woman can hide and say she is a Gentile; a man cannot. One neither strong nor able to pass would be in danger. The text spells Rebbi Immi רבי אמי, the Jerusalem Talmud name of Rabbi Ammi. Rebbi Abin is taken to be rabbi-avin-(ravin). -/
namespace Talmud.WomanCanSayIAmAGentile
open Catalog

def words : List String := ["תַּנֵּי.", "אֵין", "מוֹכְרִין", "לָהֶן", "לֹא", "זַיִין", "וְלֹא", "כְלֵי", "זַיִין.", "וְאֵין", "מַשְׁחִיזִין", "לָהֶן", "אֶת", "הַזַּיִין.", "תִּיפְתָּר", "בְּעִיר", "שֶׁכּוּלָּהּ", "גּוֹיִם.", "וְאֵין", "הָאִשָּׁה", "בִּכְלָל", "שְׁפִיכוּת", "דָּמִים.", "אָמַר", "רִבִּי", "אִמִּי.", "תִּיפְתָּר", "בִּבְרִיאָה.", "אָמַר", "רִבִּי", "אַבִּין.", "וַאֲפִילוּ", "תֵימַר", "יְכוֹלָה", "אִשָּׁה", "לְהַטְמִין", "אֶת", "עַצְמָהּ", "וְלוֹמַר.", "גּוֹיָה", "אֲנִי.", "וְאֵין", "הָאִישׁ", "יָכוֹל", "לְהַטְמִין", "עַצְמוֹ", "וְלוֹמַר.", "גּוֹי", "הוּא."]

abbrev safe (strong canPass : Bool) := strong || canPass

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 23).take 3 = ["אָמַר", "רִבִּי", "אִמִּי."]) else
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 28).take 3 = ["אָמַר", "רִבִּי", "אַבִּין."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 26).take 2 = ["תִּיפְתָּר", "בִּבְרִיאָה."]) ∧
    (safe true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 33).take 8 = ["יְכוֹלָה", "אִשָּׁה", "לְהַטְמִין", "אֶת", "עַצְמָהּ", "וְלוֹמַר.", "גּוֹיָה", "אֲנִי."]) ∧
    (safe s true = true ∧ safe false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WomanCanSayIAmAGentile
