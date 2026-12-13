import VerifiedTalmud.Catalog
/-! 7:10:7. The report in Rav Ḥisda’s name gives a total of two. If that total is divided into two positive counts, the only possible division is one each. The passage does not name the two components here. If both accounts retain two positive components and the reported total, they necessarily agree on the counts. Rabbi Zeira’s question of attribution needs evidence beyond the number. -/
namespace Talmud.TwoLiabilitiesInHisdaReport
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "פִינְחָס", "קוֹמֵי", "רִבִּי", "יוֹסֵה", "בְשֵׁם", "רָב", "חִסְדָּא.", "הָיְתָה", "עֲבוֹדָתָהּ", "בַּבָּנִים", "וּבַבָּנוֹת", "וְעָבְדָהּ", "בָּאָבוֹת", "וּבָאִמָּהוֹת", "חַיָיב", "שְׁתַּיִם.", "וַהֲוָה", "רִבִּי", "זְעוּרָה", "חֲדִי", "בָהּ.", "סְבַר", "מֵימַר.", "בְּשִׁיטַּת", "רִבִּי", "הִילָא", "רָבֵּיהּ", "אִיתְאֲמָרַת.", "וְעַל", "דְּרִבִּי", "לָעְזָר", "בֵּירִבִּי", "שִׁמְעוֹן", "אִיתְאֲמָרַת.", "אֲמַר", "לֵיהּ.", "וּמַה", "בְיָדָךְ.", "וְעַל", "דְּרַבָּנִין", "אִיתְאֲמָרַת.", "אֲמַר", "לֵיהּ.", "וּלְהָדָא", "צוֹרְכָת."]

def jointReport (first second : Nat) := 0 < first ∧ 0 < second ∧ first + second = 2

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 7).take 2 = ["רָב", "חִסְדָּא."]) else
  if p = «rav-zera» then decide ((words.drop 19).take 2 = ["רִבִּי", "זְעוּרָה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 9).take 9 = ["הָיְתָה", "עֲבוֹדָתָהּ", "בַּבָּנִים", "וּבַבָּנוֹת", "וְעָבְדָהּ", "בָּאָבוֹת", "וּבָאִמָּהוֹת", "חַיָיב", "שְׁתַּיִם."]) ∧
    (jointReport a b ↔ a = 1 ∧ b = 1) := by
  refine ⟨by decide, ?_⟩
  unfold jointReport
  omega

theorem consequence (a b c d : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 16).take 2 = ["חַיָיב", "שְׁתַּיִם."] ∧
     (words.drop 23).take 7 = ["סְבַר", "מֵימַר.", "בְּשִׁיטַּת", "רִבִּי", "הִילָא", "רָבֵּיהּ", "אִיתְאֲמָרַת."]) ∧
    (jointReport a b → jointReport c d → a = c ∧ b = d) := by
  refine ⟨by decide, ?_⟩
  unfold jointReport
  omega

end Talmud.TwoLiabilitiesInHisdaReport
