import VerifiedTalmud.Catalog
/-! 3:8:3. A true flag marks the case of wine bought among the Samaritans, where Rabbi Yose and Rabbi Shimon prohibit. A true flag marks the case there, spoiled retroactively. A false flag marks the case here, spoiled only from now on. -/
namespace Talmud.SpoiledFromWhen
open Catalog

def words : List String := ["תַּמָן", "תַּנִּינָן.", "הַלּוֹקֵחַ", "יַיִן", "מִבֵּין", "הַכּוּתִים.", "תַּנֵּי", "רִבִּי", "יוֹסֵי", "וְרִבִּי", "שִׁמְעוֹן", "אוֹסְרִין.", "שֶׁמָּא", "תִבָּקַע", "הַנּוֹד", "וְנִמְצָא", "שׁוֹתֶה", "טְבָלִים", "לְמַפְרֵעַ.", "וְהָדָא", "מַתְנִיתָא", "לֹא", "כְרִבִּי", "יוֹסֵי", "וּכְרִבִּי", "שִּׁמְעוֹן.", "אָמַר", "רִבִּי", "זְעִירָה.", "תַּמָּן", "לְמַפְרֵעַה", "נִתְקַלְקְלָה.", "בְּרַם", "הָכָא", "מִיכָּן", "וְהֵילַךְ", "נִתְקַלְקְלוּ."]

abbrev retroactive (there : Bool) := there

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 3 = ["רִבִּי", "יוֹסֵי", "וְרִבִּי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 3 = ["וְרִבִּי", "שִׁמְעוֹן", "אוֹסְרִין."]) else
  if p = «rav-zera» then decide ((words.drop 28).take 1 = ["זְעִירָה."]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 12).take 7 = ["שֶׁמָּא", "תִבָּקַע", "הַנּוֹד", "וְנִמְצָא", "שׁוֹתֶה", "טְבָלִים", "לְמַפְרֵעַ."]) ∧
    (retroactive t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 29).take 3 = ["תַּמָּן", "לְמַפְרֵעַה", "נִתְקַלְקְלָה."] ∧
     (words.drop 32).take 5 = ["בְּרַם", "הָכָא", "מִיכָּן", "וְהֵילַךְ", "נִתְקַלְקְלוּ."]) ∧
    (retroactive a ≠ retroactive b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SpoiledFromWhen
