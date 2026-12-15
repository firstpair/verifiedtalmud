import VerifiedTalmud.Catalog
/-! 1:1:6. They do; both are judged by three. The first flag is a robbery case; the second an injury case. The verse is explained in its plain sense, in line with Rebbi Yose bar Ḥalafta. The first flag is a robbery case; the second an injury case. -/
namespace Talmud.PlainSenseOfTheVerse
open Catalog

def words : List String := ["לֹא", "הֵן", "גְּזֵילוֹת", "הֵן", "חֲבָלוֹת.", "אַשְׁכָּח", "תַּנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "וְאֵלֶּה", "הַמִּשְׁפָּטִים", "אֲשֶׁר", "תָּשִׂים", "לִפְנֵיהֶם.", "אֲתַא", "מֵימַר", "לָךְ", "כִּפְשׁוּטָהּ", "דְּקִרְיָיא.", "וַתְיָיא", "כְרִבִּי", "יוֹסֵי", "בַּר", "חֲלַפְתָּא."]

abbrev sameRules (robbery injury : Bool) : Bool := robbery || injury

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 4 = ["תַּנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 22).take 3 = ["כְרִבִּי", "יוֹסֵי", "בַּר"]) else
  false

theorem textualCase (r i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 4 = ["לֹא", "הֵן", "גְּזֵילוֹת", "הֵן"]) ∧
    (sameRules true i = true ∧ sameRules r true = true ∧ sameRules false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 4 = ["וְאֵלֶּה", "הַמִּשְׁפָּטִים", "אֲשֶׁר", "תָּשִׂים"]) ∧
    (sameRules r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PlainSenseOfTheVerse
