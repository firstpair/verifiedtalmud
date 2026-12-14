import VerifiedTalmud.Catalog
/-! 16:4:3–4. The first flag marks a calm sea; the second marks that the onlooker saw no creature in any direction. The first flag marks that only the leg was found; the second marks waiting long enough for him to have been torn apart. Rebbi Yose agrees. The Amora Rebbi Yose is assumed to be Rebbi Yose bar Zevida, the project’s convention. -/
namespace Talmud.CalmSeaAndTheBankerOfAcco
open Catalog

def paragraph3 : List String := ["אָמַר", "רִבִּי", "אַבָּהוּ.", "אִם", "הַיָּם", "גַּלֵינִי", "וְהִבִּיט", "לְאַרְבַּע", "רוּחוֹתָיו", "וְרָאָה", "שֶׁאֵין", "שָׁם", "בִּרְיָיה.", "מִשִּׂיאִין", "אֶת", "אִשְׁתּוֹ."]
def paragraph4 : List String := ["וְשׁוּב", "מַעֲשֶׂה", "בְעַסְיָא", "בְּאֶחָד", "שֶׁשִּׁילְשְׁלוּהוּ", "הַיָּם", "וְלֹא", "עָלָה", "בְיָדָם", "אֶלָּא", "רַגְלוֹ.", "תַּנֵּי.", "רָצוּ", "לַחֲתוֹךְ", "סְפּוֹגִים", "וּבָאוּ", "וּמָצְאוּ", "אוֹתוֹ", "שׁוּלְחָנִי", "בְעַכּוֹ.", "רִבִּי", "חַגַּי", "בָּעֵי", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "לֹא", "מִסְתַּבְּרָא", "נוֹתְנִין", "לוֹ", "שָָׁהוּת", "כְּדֵי", "טְרֵיפָה.", "אָמַר", "לֵיהּ.", "אַף", "אֲנָא", "סָבוּר", "כֵּן."]

def words : List String := paragraph3 ++ paragraph4
abbrev wifeMayRemarry (seaCalm noCreatureSeen : Bool) := seaCalm && noCreatureSeen
abbrev presumedDead (onlyLegFound timeForTearing : Bool) := onlyLegFound && timeForTearing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "אַבָּהוּ."]) else
  if p = «rabbi-haggai» then decide ((words.drop 36).take 3 = ["רִבִּי", "חַגַּי", "בָּעֵי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 39).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 3).take 10 = ["אִם", "הַיָּם", "גַּלֵינִי", "וְהִבִּיט", "לְאַרְבַּע", "רוּחוֹתָיו", "וְרָאָה", "שֶׁאֵין", "שָׁם", "בִּרְיָיה."]) ∧
    (wifeMayRemarry true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 42).take 7 = ["לֹא", "מִסְתַּבְּרָא", "נוֹתְנִין", "לוֹ", "שָָׁהוּת", "כְּדֵי", "טְרֵיפָה."]) ∧
    (presumedDead true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CalmSeaAndTheBankerOfAcco
