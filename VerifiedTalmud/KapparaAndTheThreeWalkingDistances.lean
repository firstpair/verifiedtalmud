import VerifiedTalmud.Catalog
/-! 6:2:4. The six ordered place markers form three start and end pairs. Each reported walking measure is local to its example. No distance conversion is assumed. Suppose each route supplies a minimum distance on a common scale. Agreement on every test length forces the thresholds to coincide. The text does not give that additional evidence. -/
namespace Talmud.KapparaAndTheThreeWalkingDistances
open Catalog

def words : List String := ["אֵין", "לוֹבְשִׁין", "מִנְעָלִין", "וְסַנְדָּלִין", "חֲדָשִׁים", "אֶלָּא", "אִם", "כֵּן", "לָבְשָׁן", "וְהָלַךְ", "בָּהֶן", "מִבְּעוֹד", "יוֹם.", "כַּמָּה", "יְהֵא", "בְהִילּוּכָן.", "בְּנֵי", "בֵרַתֵיהּ", "דְּבַר", "קַפָּרָא", "אָמְרִין.", "מִבֵּית", "רַבָּא", "דְּבַר", "קַפָּרָא", "עַד", "בֵּית", "רַבֵּיהּ", "דְרִבִּי", "הוֹשֵׁעַ.", "צִיפּוֹרָאֵי", "אָמְרִין.", "מִן", "כְּנִישְׁתָּא", "דְבַבְלָאֵי", "עַד", "דַּרְתֵיהּ", "דְרִבִּי", "חָמָא", "בַּר", "חֲנִינָה.", "טִיבֵּרִאֵי", "אָמְרִין.", "מִן", "סִדְרָא", "רוֹבָא", "עַד", "חָנוּתֵיהּ", "דְרִבִּי", "הוֹשַׁעְיָה."]

def routes : List Nat := [21, 25, 32, 35, 43, 46]
def passes (length threshold : Nat) := threshold ≤ length

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 18).take 2 = ["דְּבַר", "קַפָּרָא"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 38).take 3 = ["חָמָא", "בַּר", "חֲנִינָה."]) else
  false

theorem textualCase  :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 13).take 3 = ["כַּמָּה", "יְהֵא", "בְהִילּוּכָן."] ∧
     (words.drop 30).take 2 = ["צִיפּוֹרָאֵי", "אָמְרִין."] ∧
     (words.drop 41).take 2 = ["טִיבֵּרִאֵי", "אָמְרִין."]) ∧
    (routes.Pairwise (· < ·) ∧ routes.length = 2*3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 21).take 4 = ["מִבֵּית", "רַבָּא", "דְּבַר", "קַפָּרָא"] ∧
     (words.drop 25).take 3 = ["עַד", "בֵּית", "רַבֵּיהּ"] ∧
     (words.drop 43).take 3 = ["מִן", "סִדְרָא", "רוֹבָא"] ∧
     (words.drop 46).take 2 = ["עַד", "חָנוּתֵיהּ"]) ∧
    ((∀ d, passes d a ↔ passes d b) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold passes; constructor
  · intro h; have l := (h a).mp (Nat.le_refl a); have r := (h b).mpr (Nat.le_refl b); omega
  · rintro rfl d; rfl

end Talmud.KapparaAndTheThreeWalkingDistances
