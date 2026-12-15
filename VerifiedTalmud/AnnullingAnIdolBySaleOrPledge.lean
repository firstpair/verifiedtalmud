import VerifiedTalmud.Catalog
/-! 4:5:1. The flags mark physical defacement by its gentile owner, that the ruling follows Rebbi, and a sale or pledge. Cutting off the tip of the ear, nose or finger annuls it; spitting or throwing excrement before it does not. Rebbi (Rabbi Yehuda HaNasi) says a sale or pledge annuls it; the Sages say it does not. -/
namespace Talmud.AnnullingAnIdolBySaleOrPledge
open Catalog

def words : List String := ["משנה:", "כֵּיצַד", "מְבַטְּלָהּ", "קָטַע", "רֹאשׁ", "אוֹזְנָהּ", "רֹאשׁ", "חוֹטְמָהּ", "רֹאשׁ", "אֶצְבָּעָהּ.", "פְּחָסָהּ", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "חִיסֵּירָהּ", "בִּיטְּלָהּ.", "רָקַק", "בְּפָנֶיהָ", "הִשְׁתִּין", "בְּפָנֶיהָ", "גֵּרְרָהּ", "וְזָרַק", "בָּהּ", "אֶת", "הַצּוֹאָה", "הֲרֵי", "זוֹ", "אֵינָהּ", "בְּטֵילָה.", "מְכָרָהּ", "אוֹ", "מִישְׁכְּנָהּ", "רִבִּי", "אוֹמֵר", "בִּיטֵּל", "וַחֲכָמִים", "אוֹמְרִים", "לֹא", "בִיטֵּל:"]

abbrev annulled (defaced rebbiView sold : Bool) : Bool := defaced || (rebbiView && sold)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 33).take 1 = ["רִבִּי"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 3).take 5 = ["קָטַע", "רֹאשׁ", "אוֹזְנָהּ", "רֹאשׁ", "חוֹטְמָהּ"]) ∧
    (annulled true r s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 33).take 6 = ["רִבִּי", "אוֹמֵר", "בִּיטֵּל", "וַחֲכָמִים", "אוֹמְרִים", "לֹא"]) ∧
    (annulled false r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AnnullingAnIdolBySaleOrPledge
