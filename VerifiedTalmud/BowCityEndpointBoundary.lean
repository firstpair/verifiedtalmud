import VerifiedTalmud.Catalog
/-! 5:1:10. Rabbi Abba and Rav Yehuda report Rav’s distinction for a city shaped like a bow. With ranges of two thousand cubits from the two ends, strict overlap disappears in the step from 3,999 to 4,000. Measuring half-cubits, a point strictly within two thousand cubits of both ends exists exactly below the four-thousand-cubit threshold. The midpoint works even for an odd number of cubits. -/
namespace Talmud.BowCityEndpointBoundary
open Catalog

def words : List String := ["רִבִּי", "בָּא", "רַב", "יְהוּדָה", "בְשֵׁם", "רַב.", "עִיר", "שֶׁהִיא", "בְנוּיָה", "כְמִין", "קֶשֶׁת.", "אִם", "יֵשׁ", "בֵּין", "זוֹ", "לְזוֹ", "אַרְבָּעַת", "אֲלָפִים", "חָסֵר", "אַחַת.", "מְהַלֵּךְ", "אֶת", "כּוּלָּהּ", "וְחוּצָה", "לָהּ", "אַלְפַּיִם", "אַמָּה.", "אַרְבָּעַת", "אֲלָפִים.", "אֵין", "לוֹ", "מִמְּקוֹם", "עֵירוּבוֹ", "אֶלָּא", "אַלְפַּיִם", "אַמָּה.", "אָמַר", "רִבִּי", "אָחָא.", "סָבַר", "רִבִּי", "שְׁמוּאֵל.", "אִין", "יִתֵּן", "סַנְדָּלוֹי", "הָכָא", "הוּא", "אֲתֵי", "בְּרָא", "וְנַסֵּי", "לוֹן.", "וְאִין", "יִתֵּן", "סַנְדָּלוֹי", "הָכָא", "הוּא", "אֲתֵי", "בְּרָה", "וְנַסֵּי", "לוֹן.", "מִן", "כָּאן", "אֲתַא", "בְרָא", "וּמִן", "כָּאן", "אֲתַא", "בְרָא.", "מֵרוּחַ", "אַחַת", "אָסוּר", "מִשְׁתֵּי", "רוּחוֹת", "מוּתָּר."]

def meetInside (gap : Nat) := gap < 2000+2000

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «rav» then decide ((words.drop 4).take 2 = ["בְשֵׁם", "רַב."]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 4 = ["אַרְבָּעַת", "אֲלָפִים", "חָסֵר", "אַחַת."] ∧
     (words.drop 27).take 9 = ["אַרְבָּעַת", "אֲלָפִים.", "אֵין", "לוֹ", "מִמְּקוֹם", "עֵירוּבוֹ", "אֶלָּא", "אַלְפַּיִם", "אַמָּה."]) ∧
    ((meetInside g ∧ ¬ meetInside (g+1)) ↔ g = 3999) := by
  refine ⟨by decide, ?_⟩
  unfold meetInside
  omega

theorem consequence (g : Nat) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 5 = ["עִיר", "שֶׁהִיא", "בְנוּיָה", "כְמִין", "קֶשֶׁת."] ∧
     (words.drop 20).take 7 = ["מְהַלֵּךְ", "אֶת", "כּוּלָּהּ", "וְחוּצָה", "לָהּ", "אַלְפַּיִם", "אַמָּה."]) ∧
    (meetInside g ↔ ∃ x : Nat, x ≤ 2*g ∧ x < 4000 ∧ 2*g-x < 4000) := by
  refine ⟨by decide, ?_⟩
  unfold meetInside
  constructor
  · intro h
    exact ⟨g, by omega⟩
  · rintro ⟨x,h⟩
    omega

end Talmud.BowCityEndpointBoundary
