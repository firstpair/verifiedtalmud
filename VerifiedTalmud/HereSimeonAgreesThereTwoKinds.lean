import VerifiedTalmud.Catalog
/-! 6:1:3. The first flag marks the case of sale here, the second chaff in the produce. Here he accepts; there the measure is reduced. The first flag marks two kinds, the second Rebbi Simeon’s view. He says two kinds do not combine; here, with one kind, he agrees. Rebbi Simeon of the Mishnah is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.HereSimeonAgreesThereTwoKinds
open Catalog

def words : List String := ["הָכָא", "מְקַבֵּל", "עָלָיו.", "בְּרַם", "תַּמָּן", "יְמָעֵט.", "הָכָא", "וּבִלְבַד", "טְנוּפָה.", "בְּרַם", "תַּמָּן", "מִין.", "הָכָא", "וּבִלְבַד", "כְּדֶרֶךְ", "מַגָּעוֹ.", "בְּרַם", "תַּמָּן", "וּבִלְבַד", "כְּדֶרֶךְ", "מִשּׂוֹאוֹ.", "הָכָא", "רִבִּי", "שִׁמְעוֹן", "מוֹדֶה.", "בְּרַם", "תַּמָּן", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "שְׁנֵי", "מִינִין", "הֵן", "וְאֵין", "מִצְטָרְפִין."]

abbrev combine (twoKinds simeonView : Bool) := !(twoKinds && simeonView)
abbrev acceptsAsIs (saleCase hasChaff : Bool) := saleCase || !hasChaff

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 21).take 4 = ["הָכָא", "רִבִּי", "שִׁמְעוֹן", "מוֹדֶה."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["הָכָא", "מְקַבֵּל", "עָלָיו.", "בְּרַם", "תַּמָּן", "יְמָעֵט."]) ∧
    (acceptsAsIs true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (k : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 30).take 5 = ["שְׁנֵי", "מִינִין", "הֵן", "וְאֵין", "מִצְטָרְפִין."]) ∧
    (combine k true = !k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.HereSimeonAgreesThereTwoKinds
