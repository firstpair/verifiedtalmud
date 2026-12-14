import VerifiedTalmud.Catalog
/-! 5:4:3. The answer makes the second follow the first, which the husband did not annul. Count days of the naziriteship she is treated as declaring. -/
namespace Talmud.SecondVowLashes
open Catalog

def words : List String := ["פְּשִׁיטָא", "דָא", "מִילְּתָא.", "לֹא", "הֵיפֵר", "לָהּ", "בַּעֲל", "הָרִאשׁוֹנָה", "וְעָמְדָה", "בְנִדְרָהּ", "לוֹקָה.", "שְׁנִיָיה", "מָהוּ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "מֵאַחַר", "שֶׁזּוֹ", "לוֹקָה", "זוֹ", "לוֹקָה.", "אָמַר", "רִבִּי", "יוּדָן.", "וּתְנַיי", "בֵית", "דִּין", "הוּא.", "וְתֵיעָשֶׂה", "שְׁנִיָיה", "כְּאוֹמֶרֶת.", "הֲרֵינִי", "נְזִירָה", "ל׳", "יוֹם.", "רִבִּי", "שִׁמעוֹן", "כְּדַעְתֵּיהּ", "דְּאָמַר.", "בְּמִגְבָּה", "הַדָּבָר", "תָּלוּי."]

abbrev lashed (firstLashed : Bool) := firstLashed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 23).take 1 = ["יוּדָן."]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 36).take 1 = ["שִׁמעוֹן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 5 = ["מֵאַחַר", "שֶׁזּוֹ", "לוֹקָה", "זוֹ", "לוֹקָה."]) ∧
    (lashed f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Nat) :
    (inPassage «rabbi-yudan» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 31).take 4 = ["הֲרֵינִי", "נְזִירָה", "ל׳", "יוֹם."]) ∧
    (d = 30 → d + d = 60 ∧ 29 < d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SecondVowLashes
