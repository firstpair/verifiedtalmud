import VerifiedTalmud.Catalog
/-! 9:1:3. The first flag marks the heads of the tribes, the second any other Sage. The chapter is hung on the heads so that they can dissolve vows. The first flag marks the claim that there are no vows, the second that the Torah provides people who dissolve them. Together they would uproot the chapter. -/
namespace Talmud.HeadsOfTheTribesDissolveVows
open Catalog

def words : List String := ["אִם", "כֵּן", "אֵין", "נְדָרִים.", "לֹא", "יְהוּ", "נְדָרִים.", "וְהָכְתִיב", "וַיְדַבֵּר", "מֹשֶׁה", "אֶל", "רָאשֵׁי", "הַמַּטּוֹת.", "תָּלָה", "הַפָּרָשָׁה", "בְרָאשֵׁי", "הַמַּטּוֹת.", "שֶׁיְּהוּ", "מַתִּירִין", "אֶת", "נִדְרֵיהֶן.", "אִם", "אוֹמֵר", "אַתְּ", "כֵּן", "נִמְצֵאת", "עוֹקֵר", "פָּרָשַׁת", "נְדָרִים", "מִן", "הַתּוֹרָה."]

abbrev dissolvable (headsOfTribes sage : Bool) := headsOfTribes || sage
abbrev uprootsChapter (claimNoVows dissolversExist : Bool) := claimNoVows && dissolversExist

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 8).take 2 = ["וַיְדַבֵּר", "מֹשֶׁה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 13).take 4 = ["תָּלָה", "הַפָּרָשָׁה", "בְרָאשֵׁי", "הַמַּטּוֹת."]) ∧
    (dissolvable true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 25).take 6 = ["נִמְצֵאת", "עוֹקֵר", "פָּרָשַׁת", "נְדָרִים", "מִן", "הַתּוֹרָה."]) ∧
    (uprootsChapter true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HeadsOfTheTribesDissolveVows
