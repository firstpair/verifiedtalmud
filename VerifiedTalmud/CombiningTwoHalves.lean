import VerifiedTalmud.Catalog
/-! 3:3:9. In the distinction reported by Rabbi Yirmeya in Rabbi Zeira’s name, combining in a vessel changes whether a full olive is present only when each portion is half an olive. The reply distinguishes ḥalla from leaven. In the leaven model, if a portion already suffices by itself, the vessel cannot reverse that result. -/
namespace Talmud.CombiningTwoHalves
open Catalog

def words : List String := ["רִבִּי", "יִרְמְיָה", "בָעֵי.", "וְיַפְרִידֶינָהּ", "וְיַשְׁלִיכֶנָהּ", "לַאֲוֵיר", "הַבַּיִת", "וְיִקְרָא", "לָהּ", "שֵׁם.", "תַּמָּן", "אָמַר", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "זְעוּרָה.", "שְׁנֵי", "חֲצָיֵי", "זֵיתִים", "בְּתוֹךְ", "הַבַּיִת.", "אֵין", "הַבַּיִת", "מְצָרֵף.", "בְּכֶלִי", "הַכֶּלִי", "מְצָרֵף.", "וְהָכָא", "הוּא", "אוֹמֵר", "(אָכֵן)", "[הָכֵן].", "אָמַר", "רִבִּי", "יוֹסֵה.", "עַד", "שֶׁהוּא", "בָאֲוֵיר", "הַבַּיִת", "יִקְרָא", "לָהּ", "שֵׁם.", "אֲוֵיר", "הַבַּיִת", "מְצָרֵף", "לַחַלָּה.", "אֵין", "קַרְקַע", "הַבַּיִת", "מְצָרֵף", "לַחָמֵץ."]

def reaches (vessel : Bool) (a b : Nat) := if vessel then 2 ≤ a+b else 2 ≤ a ∨ 2 ≤ b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rav-zera» then decide ((words.drop 15).take 2 = ["רִבִּי", "זְעוּרָה."]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 17).take 11 = ["שְׁנֵי", "חֲצָיֵי", "זֵיתִים", "בְּתוֹךְ", "הַבַּיִת.", "אֵין", "הַבַּיִת", "מְצָרֵף.", "בְּכֶלִי", "הַכֶּלִי", "מְצָרֵף."]) ∧
    ((reaches true a b ∧ ¬reaches false a b) ↔ a = 1 ∧ b = 1) := by
  refine ⟨by decide, ?_⟩
  simp [reaches]
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 43).take 9 = ["אֲוֵיר", "הַבַּיִת", "מְצָרֵף", "לַחַלָּה.", "אֵין", "קַרְקַע", "הַבַּיִת", "מְצָרֵף", "לַחָמֵץ."]) ∧
    (reaches false a b → reaches true a b) := by
  refine ⟨by decide, ?_⟩
  simp [reaches]
  omega

end Talmud.CombiningTwoHalves
