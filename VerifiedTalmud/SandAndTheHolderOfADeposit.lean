import VerifiedTalmud.Catalog
/-! 4:1:5. Use signed levels relative to neutral. A unit step represents direction alone, without a quantitative heat claim. Straw returns the incoming level in the analogy. For either nonneutral input this differs from the direction attributed to sand. -/
namespace Talmud.SandAndTheHolderOfADeposit
open Catalog

def words : List String := ["וְלֹא", "בַחוֹל.", "תַּמָּן", "תַּנִּינָן.", "מַטִּילִין", "אוֹתוֹ", "לַחוֹל", "בִּשְׁבִיל", "שֶׁיַּמְתִּין.", "הָהֵן", "חָלָא", "מִירְתַּח", "רִתְחָא", "וּמֵיצָן", "צוֹנְנָה.", "הָהֵן", "תֶּבֶן", "בַּעַל", "פִּקָּדוֹן", "הוּא.", "כַּמָּה", "דְאַתְּ", "יְהִיב", "לֵהּ", "הוּא", "יְהִיב", "לָךְ."]

abbrev sand421 (x : Int) := if x < 0 then x-1 else if 0 < x then x+1 else x
abbrev straw421 (x : Int) := x

theorem textualCase (x : Int) :
    ((words.drop 9).take 6 = ["הָהֵן", "חָלָא", "מִירְתַּח", "רִתְחָא", "וּמֵיצָן", "צוֹנְנָה."]) ∧
    ((x < 0 → sand421 x < x) ∧ (0 < x → x < sand421 x)) := by
  refine ⟨by decide, ?_⟩
  unfold sand421
  split
  · omega
  · split <;> omega

theorem consequence (x : Int) :
    ((words.drop 15).take 12 = ["הָהֵן", "תֶּבֶן", "בַּעַל", "פִּקָּדוֹן", "הוּא.", "כַּמָּה", "דְאַתְּ", "יְהִיב", "לֵהּ", "הוּא", "יְהִיב", "לָךְ."]) ∧
    (x ≠ 0 → straw421 x ≠ sand421 x) := by
  refine ⟨by decide, ?_⟩
  unfold straw421 sand421
  split
  · omega
  · split <;> omega

end Talmud.SandAndTheHolderOfADeposit
