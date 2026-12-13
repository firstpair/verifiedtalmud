import VerifiedTalmud.Catalog
/-! 15:4:2. In Rabbi Yose’s example the stated reason for distrust is removed when there are children. In a model allowing an independent bar, changing this fact changes the result precisely when no such bar remains. Hold the relationship fixed and assume no independent bar. A rule based solely on that fixed relationship cannot reproduce both decisions about the witness. -/
namespace Talmud.YoseAndTheEffectOfChildrenOnTestimony
open Catalog

def words : List String := ["הלכה:", "הַכֹּל", "נֶאֱמָנִים", "לְהַעִידָהּ", "כול׳.", "תַּנֵּי.", "כְּשֵׁם", "שֶׁאֵינָן", "נֶאֱמָנוֹת", "עָלֶיהָ", "כָּךְ", "אֵינָהּ", "נֶאֱמֶנֶת", "עֲלֵיהֶן.", "בֶּן", "חֲמוֹתָהּ", "כְּבַת", "חֲמוֹתָהּ.", "בֶּן", "בַּעֲלָהּ", "כְּבַת", "בַּעֲלָהּ.", "צָרָתָהּ", "אֲפִילוּ", "נְשׂוּאָה.", "יְבִמְתָּהּ", "אֲפִילוּ", "אֲחוֹתָהּ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "מַתְנִיתָא", "אָ‍מְרָה", "כֵן", "שֶׁלֹּא", "עָשׂוּ", "זְכָרִים", "כִּנְקֵיבוֹת.", "דְּתַנִינָן", "תַּמָּן.", "שֶׁאֵין", "הָאִשָּׁה", "נֶאֱמֶנֶת", "לוֹמַר.", "מֵת", "יְבָמִי.", "שֶׁתִּינָּשֵׂא.", "וְלֹא", "מֵתָה", "אֲחוֹתוֹ.", "שֶׁתִּיכָּנֵס", "לְבֵיתָהּ.", "מִפְּנֵי", "שֶׁאֵין", "לָהּ", "בָנִים.", "אֲבָל", "אִם", "יֵשּׁ", "לָהּ", "בָּנִים", "נֶאֱמֶנֶת."]

def trust (otherBar children : Bool) := !otherBar && children

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 29).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 40).take 4 = ["שֶׁאֵין", "הָאִשָּׁה", "נֶאֱמֶנֶת", "לוֹמַר."] ∧
     (words.drop 52).take 4 = ["מִפְּנֵי", "שֶׁאֵין", "לָהּ", "בָנִים."] ∧
     (words.drop 56).take 6 = ["אֲבָל", "אִם", "יֵשּׁ", "לָהּ", "בָּנִים", "נֶאֱמֶנֶת."]) ∧
    (trust x true ≠ trust x false ↔ x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 44).take 2 = ["מֵת", "יְבָמִי."] ∧
     (words.drop 47).take 3 = ["וְלֹא", "מֵתָה", "אֲחוֹתוֹ."] ∧
     (words.drop 56).take 6 = ["אֲבָל", "אִם", "יֵשּׁ", "לָהּ", "בָּנִים", "נֶאֱמֶנֶת."]) ∧
    (¬ ∃ answer, ∀ children, answer = trust false children) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨x,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.YoseAndTheEffectOfChildrenOnTestimony
