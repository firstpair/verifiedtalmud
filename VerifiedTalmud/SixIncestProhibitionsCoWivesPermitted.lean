import VerifiedTalmud.Catalog
/-! 1:5:1–2. The list holds the mishna’s six women: mother, father’s wife, father’s sister, paternal sister, wife of the father’s brother and wife of the paternal brother. Their co-wives are permitted, because these women may be married to others. The flags mark that the woman is one of the six and that she could marry the brothers without sin. They are more stringent in that they cannot. Rebbi Ḥiyya, who teaches this, is the Tanna Rabbi Ḥiyya the Great. -/
namespace Talmud.SixIncestProhibitionsCoWivesPermitted
open Catalog

def paragraph1 : List String := ["משנה:", "שֵׁשׁ", "עֲרָיוֹת", "חֲמוּרוֹת", "מֵאֵילּוּ", "מִפְּנֵי", "שֶׁנְּשׂוּאוֹת", "לָאֲחֵרִים", "צָרוֹתֵיהֶן", "מוּתָּרוֹת.", "אִמּוֹ", "וְאֵשֶׁת", "אָבִיו", "וָאֲחוֹת", "אָבִיו", "אֲחוֹתוֹ", "מֵאָבִיו.", "וְאֵשֶׁת", "אֲחִי", "אָבִיו", "וְאֵשֶׁת", "אָחִיו", "מֵאָבִיו."]
def paragraph2 : List String := ["הלכה:", "שֵׁשׁ", "עֲרָיוֹת", "חֲמוּרוֹת", "מֵאֵילּוּ", "מִפְּנֵי", "שֶׁהֵן", "נְשׂוּאוֹת", "לָאֲחֵרִים", "כול׳.", "מַה", "אִינָּה", "חֲמוּרָה.", "הָכָא", "כָרֵת", "וְהָכָא", "כָרֵת.", "הָכָא", "מַמְזֵר", "וְהָכָא", "מַמְזֵר.", "מַהוּ", "חֲמוּרוֹת.", "שֶׁאֵינָן", "יְכוֹלוֹת", "לְהִינָּשֶׂא", "לָאַחִים", "שֶׁלֹּא", "בַעֲבֵירָה.", "וְתַנֵּי", "רִבִּי", "חִיָיה", "כֵן.", "וְכוּלָּן", "אִם", "יְכוֹלוֹת", "לְהִינָּשֶׂא", "לָאַחִין", "שֶׁלֹּא", "בַעֲבֵירָה", "צָרוֹתֵיהֶן", "פְּטוּרוֹת", "מִן", "הַחֲלִיצָה", "וּמַן", "הַיִּבּוּם."]

def words : List String := paragraph1 ++ paragraph2
abbrev sixList : List String := ["mother", "fathers wife", "fathers sister", "paternal sister", "wife of fathers brother", "wife of paternal brother"]
abbrev stricter (inSix canMarryBrothersLicitly : Bool) : Bool := inSix && !canMarryBrothersLicitly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 53).take 2 = ["רִבִּי", "חִיָיה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 1).take 4 = ["שֵׁשׁ", "עֲרָיוֹת", "חֲמוּרוֹת", "מֵאֵילּוּ"]) ∧
    (n + sixList.length = n + 6) := by
  refine ⟨by decide, ?_⟩
  simp [sixList]

theorem consequence (s c : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 52).take 4 = ["וְתַנֵּי", "רִבִּי", "חִיָיה", "כֵן."]) ∧
    (stricter s c = true ↔ s = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.SixIncestProhibitionsCoWivesPermitted
