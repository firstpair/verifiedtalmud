import VerifiedTalmud.Catalog
/-! 7:5:4. The first flag marks fourth-year fruit, the second reading הילולים (praises) as חילולים (redemption). Rebbi Zeira asked this before Rebbi Abbahu. The rabbis do not refrain from equating ה and ח; either letter gives the reading. The flags mark the text having ה and having ח. -/
namespace Talmud.HolyForPraisesHolyForRedemption
open Catalog

def words : List String := ["רִבִּי", "זְעִירָה", "בְּעִי", "קוֹמֵי", "רִבִּי", "אַבָּהוּ", "מְנַיִין", "שֶׁהוּא", "טָעוּן", "חִילּוּל", "קוֹדֶשׁ", "הִילּוּלִים", "קוֹדֶשׁ", "חִילּוּלִים", "לָא", "מִתְמַנְעִין", "רַבָּנִין", "בֵּין", "הֵ״י", "לְחֵי״ת."]

abbrev interchangeable (heh het : Bool) : Bool := heh || het
abbrev needsRedemption (fourthYear readAsHillul : Bool) : Bool := fourthYear && readAsHillul

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["רִבִּי", "זְעִירָה", "בְּעִי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 3).take 3 = ["קוֹמֵי", "רִבִּי", "אַבָּהוּ"]) else
  false

theorem textualCase (f r : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 6).take 4 = ["מְנַיִין", "שֶׁהוּא", "טָעוּן", "חִילּוּל"]) ∧
    (needsRedemption f r = true ↔ (f = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

theorem consequence (h c : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 14).take 6 = ["לָא", "מִתְמַנְעִין", "רַבָּנִין", "בֵּין", "הֵ״י", "לְחֵי״ת."]) ∧
    (interchangeable h c = false ↔ (h = false ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

end Talmud.HolyForPraisesHolyForRedemption
