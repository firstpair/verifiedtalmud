import VerifiedTalmud.Catalog
/-! 3:1:1. The flags mark Rabban Simeon ben Gamliel’s view, fish, and an animal that still needs catching. The first Tanna forbids fish and permits wild animals and fowl. The flags are as above. Not all vivaria are alike: whatever still needs catching is forbidden, whatever does not is permitted. He is taken to be the Tanna of the Mishnah, Rabban Shimon ben Gamliel of Usha. -/
namespace Talmud.VivariaThatNeedCatching
open Catalog

def words : List String := ["משנה:", "אֵין", "צָדִין", "דָּגִים", "מִן", "הַבִּיבָרִין", "וְאֵין", "נוֹתְנִין", "לִפְנֵיהֶן", "מְזוֹנוֹת.", "אֲבָל", "צָדִין", "חַיָּה", "וָעוֹף", "מִן", "הַבִּיבָרִין", "וְנוֹתְנִין", "לִפְנֵיהֶן", "מְזוֹנוֹת.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "לֹא", "כָל", "הַבִּיבָרִין", "שָׁוִין.", "זֶה", "הַכְּלָל", "כָּל", "הַמְחוּסָּר", "צִידָה", "אָסוּר.", "וְשֶׁאֵינוֹ", "מְחוּסָּר", "צִידָה", "מוּתָּר:"]

abbrev mayCatch (rsbgView fish needsCatching : Bool) := if rsbgView then !needsCatching else !fish

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 19).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 1).take 5 = ["אֵין", "צָדִין", "דָּגִים", "מִן", "הַבִּיבָרִין"]) ∧
    (mayCatch false true n = false ∧ mayCatch false false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 30).take 4 = ["כָּל", "הַמְחוּסָּר", "צִידָה", "אָסוּר."]) ∧
    (mayCatch true f true = false ∧ mayCatch true f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.VivariaThatNeedCatching
