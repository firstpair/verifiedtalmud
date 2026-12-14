import VerifiedTalmud.Catalog
/-! 13:2:2–3. A canopy is made for her, she is adorned, and a man is named to her. One who keeps the bill given with another object and produces it later. From this the passage infers a dispute with Rabbi Ḥananya ben Antigonos. -/
namespace Talmud.MinorWhoKeepsHerGet
open Catalog

def paragraph2 : List String := ["הלכה:", "אֵי", "זוֹ", "הִיא", "קְטַנָּה", "שֶׁהִיא", "צְרִיכָה", "לְמֵאֵן", "כול׳.", "אֵי", "זֶהוּ", "לְדַעְתָּהּ.", "עֲבַד", "לָהּ", "גְּנוֹן", "וּמְלַבְּשִׁין", "לָהּ", "קוֹזְמִידִין", "וּמַדְבְּרִין", "לָה", "גְּבַר."]
def paragraph3 : List String := ["מַה", "חֲלוּקִין", "עַל", "רִבִּי", "חֲנַנְיָה", "בֶּן", "אַנְטִיגֳנֹס.", "מִן", "מַה", "דָמַר", "רִבִּי", "יוֹחָנָן.", "אֵי", "זוֹ", "הִיא", "קְטַנָּה", "שֶׁהִיא", "צְרִיכָה", "לְהִתְגָּרֵשׁ.", "כָּל", "שֶׁנּוֹתְנִין", "לָהּ", "גִּיטָּהּ", "וְדָבָר", "אַחֵר", "עַמּוֹ", "וְהִיא", "מוֹצִיאָה", "אוֹתוֹ", "לְאַחַר", "זְמָן.", "הָדָא", "אָמְרָה.", "חֲלוּקִין", "עַל", "רִבִּי", "חֲנַנְיָה", "בֶּן", "אַנְטִיגֳנֹס."]

def words : List String := paragraph2 ++ paragraph3
abbrev withHerKnowledge (canopy adorned suitorNamed : Bool) : Bool := canopy && adorned && suitorNamed
abbrev needsGet (keepsIt producesLater : Bool) : Bool := keepsIt && producesLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 24).take 4 = ["רִבִּי", "חֲנַנְיָה", "בֶּן", "אַנְטִיגֳנֹס."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 3 = ["דָמַר", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 9 = ["עֲבַד", "לָהּ", "גְּנוֹן", "וּמְלַבְּשִׁין", "לָהּ", "קוֹזְמִידִין", "וּמַדְבְּרִין", "לָה", "גְּבַר."]) ∧
    (withHerKnowledge true true true = true ∧ withHerKnowledge true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 12 = ["כָּל", "שֶׁנּוֹתְנִין", "לָהּ", "גִּיטָּהּ", "וְדָבָר", "אַחֵר", "עַמּוֹ", "וְהִיא", "מוֹצִיאָה", "אוֹתוֹ", "לְאַחַר", "זְמָן."]) ∧
    (needsGet true true = true ∧ needsGet true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorWhoKeepsHerGet
