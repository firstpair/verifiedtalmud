import VerifiedTalmud.Catalog
/-! 7:2:30. Rebbi Abba bar Mamal forbids crushing for flavor. The model distinguishes only the two purposes stated here. Among the two stated purposes, only reducing the onion’s sharpness permits crushing. -/
namespace Talmud.OnionCrushingPurpose
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "בָּצָל", "שֶׁרִיסְּקוֹ.", "אִם", "לִיתֵּן", "טַעַם", "אָסוּר.", "אִם", "לְהוֹצִיא", "שׂוֹרְפוֹ", "מוּתָּר.", "רִבִּי", "זְעוֹרָא", "בְשֵׁם", "רַב", "הוּנָא.", "צְנוֹן", "טוֹמְנוֹ", "בַמֶּלַח.", "וּבִלְבַד", "שֶׁלֹּא", "יִשְׁהֵא.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רַב", "הוּנָא.", "כֵּלָיו", "מִבֵּית", "הָאוּמָּן", "לוֹבְשָׁן.", "וְאִם", "יִתְקְרַע", "יִתְקְרַע.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רַב", "הוּנָא.", "נִסְתַּבְּכוּ", "בְגָדָיו", "בְּקוֹצִים", "הֲרֵי", "זֶה", "מְפַשְּׁרָן", "בְּמָקוֹם", "צִינְעָה", "וּבִלְבַד", "שֶׁלֹּא", "יִקְרַע.", "אָמַר", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רַב", "הוּנָא.", "נָטַל", "טִיט", "עַל", "בְּגָדָיו", "הֲרֵי", "זֶה", "מְמָרְחוֹ", "בְיָדוֹ", "אַחַת.", "וּבִלְבַד", "שֶׁלֹּא", "יְכַסְכֵּס.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רַב", "הוּנָא.", "הָהֵן", "נִנְעָה.", "בְּחָדָא", "שָׁרֵי", "וּבִתְלַת", "אָסוּר.", "וּבְתַרָתֵּיי", "צְרִיכָה.", "הָהֵן", "דִּסְחִי.", "רַב", "הוּנָא", "וְרַב", "יְהוֹדָה.", "חַד", "אָמַר", "הָכֵין", "שָׁרִי", "וְהָכֵין", "אָסוּר.", "וְחָרָנָה", "אָמַר.", "בֵּין", "הָכֵין", "וּבֵין", "הָכֵין", "אָסוּר.", "רִבִּי", "אַבָּא", "בַּר", "זְמִינָא", "עָאַל", "מִיסְחֵי", "עִם", "רִבִּי", "זְעִירָא.", "וְלָא", "שָׁבְקֵיהּ", "עֲבַד", "דְּלָא", "הָכֵין", "וּדְּלָא", "הָכֵין."]

inductive Purpose where
  | addFlavor
  | reduceSharpness

def permitted : Purpose → Bool
  | .addFlavor => false
  | .reduceSharpness => true

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 0).take 5 = ["אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל."]) else
  false

theorem textualCase  :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 5).take 6 = ["בָּצָל", "שֶׁרִיסְּקוֹ.", "אִם", "לִיתֵּן", "טַעַם", "אָסוּר."]) ∧
    (permitted .addFlavor = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Purpose) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 11).take 4 = ["אִם", "לְהוֹצִיא", "שׂוֹרְפוֹ", "מוּתָּר."]) ∧
    (permitted p = true ↔ p = .reduceSharpness) := by
  refine ⟨by decide, ?_⟩
  cases p <;> simp [permitted]

end Talmud.OnionCrushingPurpose
