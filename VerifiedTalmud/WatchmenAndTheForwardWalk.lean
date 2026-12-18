import VerifiedTalmud.Catalog
import VerifiedTalmud.FourMilForward
/-! 2:1:14. Rabbi Abbahu reports Rabbi Yose ben Hanina’s distinction in 2:1:13. Compare the positive whole mil distances on a route ahead with those requiring a return. The analogy removes the burden for watchmen. Apply the no-return side of the preceding distinction reported by Rabbi Abbahu in Rabbi Yose ben Hanina’s name. -/
namespace Talmud.WatchmenAndTheForwardWalk
open Catalog

def words : List String := ["שׁוֹמְרֵי", "גַּנּוֹת", "וּפַרְדֵּיסִין", "מַה", "אַתְּ", "עֲבַד", "לוֹן", "כְּלִפְנֵיהֶן", "כִּלְאַחֲרֵיהֶן.", "נִישְׁמְעִינָהּ", "מִן", "הֲדָא", "הָאִשָּׁה", "יוֹשֶׁבֶת", "וְקוֹצָה", "חַלָּתָהּ", "עֲרוּמָה.", "וַהֲדָא", "אִשָּׁה", "לֹא", "בְתוֹךְ", "בֵּיתָהּ", "יוֹשֶׁבֶת", "וְתֵימַר", "אֵין", "מַטְרִיחִין", "עָלָיו.", "וְהָכָא", "אֵין", "מַטְרִיחִין", "עָלָיו."]

def context2s1p13 : List String := ["רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "שַׁבָּתַי", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "לַחַלָּה", "וְלִנְטִילַת", "יָדַיִם", "אָדָם", "מְהַלֵּךְ", "אַרְבָעַת", "מִילִין.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "הֲדָא", "דַתֵימַר", "לְפָנָיו", "אֲבָל", "לַאֲחָרָיו", "אֵין", "מַטְרִיחִין", "עָלָיו."]
abbrev travel1778 := Talmud.FourMilForward.walk
def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context2s1p13.drop 19).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context2s1p13.drop 22).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 9 = ["שׁוֹמְרֵי", "גַּנּוֹת", "וּפַרְדֵּיסִין", "מַה", "אַתְּ", "עֲבַד", "לוֹן", "כְּלִפְנֵיהֶן", "כִּלְאַחֲרֵיהֶן."]) ∧
    ((travel1778 true d ∧ ¬travel1778 false d) ↔ 1 ≤ d ∧ d ≤ 4) := by
  refine ⟨by decide, ?_⟩
  simp [travel1778, Talmud.FourMilForward.walk] <;> omega

theorem consequence (d : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 12).take 5 = ["הָאִשָּׁה", "יוֹשֶׁבֶת", "וְקוֹצָה", "חַלָּתָהּ", "עֲרוּמָה."] ∧
     (words.drop 27).take 4 = ["וְהָכָא", "אֵין", "מַטְרִיחִין", "עָלָיו."]) ∧
    (¬travel1778 false d ∧ travel1778 true 4) := by
  refine ⟨by decide, ?_⟩
  simp [travel1778, Talmud.FourMilForward.walk]

end Talmud.WatchmenAndTheForwardWalk
