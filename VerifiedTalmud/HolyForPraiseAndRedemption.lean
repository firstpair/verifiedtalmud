import VerifiedTalmud.Catalog
/-! 5:2:12. The flags mark produce called holy and the reading of hillulim, praise, as hillulim with ḥet, profanation. Holy produce that may be made profane needs redemption. The rabbis do not refrain from expounding he as ḥet, so the verse is read both ways; without that reading the verse says only praise and no redemption follows. -/
namespace Talmud.HolyForPraiseAndRedemption
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "בָּעֵא", "קוֹמֵי", "רִבִּי", "אַבָּהוּ", "מְנַיִין", "שֶׁהוּא", "טָעוּן", "פִּדְיוֹן.", "שֶׁנֶּאֱמַר", "קוֹדֶשׁ", "הִילּוּלִים", "קוֹדֶשׁ", "חִילּוּלִים", "לָא", "מִתְמַנְעִין", "דרַבָּנִין", "דָּרַשׁ", "בֵּין", "הֵ״א", "לְחֵי״ת."]

abbrev needsRedemption (holy readAsHillul : Bool) : Bool := holy && readAsHillul

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 4).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 11).take 4 = ["קוֹדֶשׁ", "הִילּוּלִים", "קוֹדֶשׁ", "חִילּוּלִים"]) ∧
    (needsRedemption true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 15).take 5 = ["לָא", "מִתְמַנְעִין", "דרַבָּנִין", "דָּרַשׁ", "בֵּין"]) ∧
    (needsRedemption h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HolyForPraiseAndRedemption
