import VerifiedTalmud.Catalog
/-! 4:4:7. The first flag marks a gentile, the second that he knows the nature of the idol. Such a gentile annuls his own idol or another’s even under duress. The first flag marks an idol that would be annulled by itself, for example by abandonment; the second the act of annulling. -/
namespace Talmud.RingWithAnIdolAndTheYouth
open Catalog

def words : List String := ["בַּר", "קַפָּרָא", "אַשְׁכָּח", "חַד", "עֶיזְקָא", "צָר.", "חַד", "טֲלִי", "אֲרָמַאי", "הֲוָה", "פְרִי", "בַּתְרֵיהּ.", "הֲוָה", "מָחִי", "לֵיהּ", "הֲוָה", "מֵיקַל", "לֵיהּ.", "הֲוָה", "אֲמַר", "לֵיהּ.", "רוֹק", "עֲלָהּ.", "וְהוּא", "לָא", "מְקַבֵּל", "עֲלוֹי.", "אַשְׁתִּין", "עֲלָהּ.", "וְהוּא", "לָא", "מְקַבֵּל", "עֲלוֹי.", "הָדָא", "אָמְרָה.", "נָכְרִי", "מְבַטֵּל", "עֲבוֹדָה", "זָרָה", "שֶׁלּוֹ", "וְשֶׁלַּחֲבֵירוֹ", "עַל", "כַּרְחוֹ.", "וְהוּא", "שֶׁיּוֹדֵעַ", "טִיב", "עֲבוֹדָה", "זָרָה", "שֶׁלּוֹ.", "הָדָא", "אָמְרָה.", "עֲבוֹדָה", "זָרָה", "שֶׁעֲבָדָהּ", "יִשְׂרָאֵל", "אֵין", "לָהּ", "בִּיטּוּל", "לְעוֹלָם.", "וְתֵיעָשֶׂה", "כַעֲבוֹדָה", "זָרָה", "שֶׁהִנִּיחוּהָ", "עוֹבְדֶיהָ", "וּתְהֵא", "בְטֵילַה.", "אָמַר", "רִבִּי", "זְעִירָא.", "כָּל", "שֶׁאִילּוּ", "מֵאֵילֶיהָ", "הִיא", "בְטֵילָה", "יִשְׂרָאֵל", "מְבַטְּלָהּ.", "וְכָל", "שֶׁאִילּוּ", "מֵאֵילֶיהָ", "אֵינָהּ", "בְּטֵילָה", "אֵין", "יִשְׂרָאֵל", "מְבַטְּלָהּ."]

abbrev annulsUnderDuress (gentile knowsNature : Bool) := gentile && knowsNature
abbrev israelAnnuls (selfAnnullable act : Bool) := selfAnnullable && act

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 0).take 3 = ["בַּר", "קַפָּרָא", "אַשְׁכָּח"]) else
  if p = «rav-zera» then decide ((words.drop 66).take 3 = ["אָמַר", "רִבִּי", "זְעִירָא."]) else
  false

theorem textualCase (k g : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 35).take 14 = ["נָכְרִי", "מְבַטֵּל", "עֲבוֹדָה", "זָרָה", "שֶׁלּוֹ", "וְשֶׁלַּחֲבֵירוֹ", "עַל", "כַּרְחוֹ.", "וְהוּא", "שֶׁיּוֹדֵעַ", "טִיב", "עֲבוֹדָה", "זָרָה", "שֶׁלּוֹ."]) ∧
    (annulsUnderDuress true true = true ∧ annulsUnderDuress false k = false ∧ annulsUnderDuress g false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases g <;> decide

theorem consequence (a : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 69).take 7 = ["כָּל", "שֶׁאִילּוּ", "מֵאֵילֶיהָ", "הִיא", "בְטֵילָה", "יִשְׂרָאֵל", "מְבַטְּלָהּ."]) ∧
    (israelAnnuls true true = true ∧ israelAnnuls false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RingWithAnIdolAndTheYouth
