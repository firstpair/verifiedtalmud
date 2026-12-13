import VerifiedTalmud.Catalog
/-! 3:4:4. In the proposed reading of Rabbi Yose the Galilean, the father was alive when the claim arose but had died by assessment. The two statements are consistent exactly when death lies between those times. Both changes of status under comparison require room for an intervening transition. The temporal argument alone leaves Rav Ḥisda’s payment question open. -/
namespace Talmud.TheOrphansFineAndItsTiming
open Catalog

def words : List String := ["בָּא", "עָלֶיהָ", "עַד", "שֶׁלֹּא", "נִתְאָרְסָה", "וְנִתְאָרְסָה", "וְנִתְגָּרְשָׁה.", "לֵית", "מִילְתָא", "דְרִבִּי", "אַחַי", "אָמְרָה", "שֶׁהוּא", "נוֹתֵן.", "וְהָתַנֵּי", "תַּחַת", "אֲשֶׁר", "עִינָּהּ.", "לְרַבּוֹת", "אֶת", "הַיְּתוֹמָה", "לִקְנָס.", "דִּבְרֵי", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי.", "אָמַר", "רִבִּי", "אַחַי.", "תִּיפְתָּר", "שֶׁבָּא", "עָלֶיהָ", "עַד", "שֶׁלֹּא", "מֵת", "אָבִיהָ", "וּמֵת", "אָבִיהָ", "כְּבָר", "נִרְאֶה", "לִיתֵּן", "לְאָבִיהָ.", "הוּא", "בָא", "עָלֶיהָ", "עַד", "שֶׁלֹּא", "מֵת", "אָבִיהָ", "וּמֵת", "אָבִיהָ", "וְהוּא", "בָא", "עָלֶיהָ", "עַד", "שֶׁלֹּא", "נִתְאָרְסָה", "וְנִתְגָּרְשָׁה.", "רִבִּי", "זְעִירָא", "אָמַר", "רַב", "חִסְדָּא", "בְעָא.", "בָּא", "עָלֶיהָ", "עַד", "שֶׁלֹּא", "נִישֵּׂאת", "וְנִישֵּׂאת.", "מִמַּה", "דְתֵימַר", "תַּמָּן", "תַּחַת", "בַּעֲלָהּ", "הִיא", "הוּא", "נוֹתֵן", "לְאָבִיהָ.", "וָכָא", "תַּחַת", "בַּעֲלָהּ", "הִיא", "הוּא", "נוֹתֵן", "לְאָבִיהָ."]

def originalClaim (event death : Nat) := event < death

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 23).take 3 = ["רִבִּי", "יוֹסֵי", "הַגָּלִילִי."]) else
  if p = «rav-zera» then decide ((words.drop 58).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rav-chisda» then decide ((words.drop 61).take 2 = ["רַב", "חִסְדָּא"]) else
  false

theorem textualCase (event assessment d : Nat) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 18).take 4 = ["לְרַבּוֹת", "אֶת", "הַיְּתוֹמָה", "לִקְנָס."] ∧
     (words.drop 30).take 12 = ["שֶׁבָּא", "עָלֶיהָ", "עַד", "שֶׁלֹּא", "מֵת", "אָבִיהָ", "וּמֵת", "אָבִיהָ", "כְּבָר", "נִרְאֶה", "לִיתֵּן", "לְאָבִיהָ."]) ∧
    ((originalClaim event d ∧ ¬ originalClaim assessment d) ↔ event < d ∧ d ≤ assessment) := by
  refine ⟨by decide, ?_⟩
  unfold originalClaim
  omega

theorem consequence (e a : Nat) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 32).take 6 = ["עַד", "שֶׁלֹּא", "מֵת", "אָבִיהָ", "וּמֵת", "אָבִיהָ"] ∧
     (words.drop 64).take 6 = ["בָּא", "עָלֶיהָ", "עַד", "שֶׁלֹּא", "נִישֵּׂאת", "וְנִישֵּׂאת."]) ∧
    ((∃ d, originalClaim e d ∧ ¬ originalClaim a d) ↔ e < a) := by
  refine ⟨by decide, ?_⟩
  unfold originalClaim
  constructor
  · rintro ⟨d,h,k⟩
    omega
  · intro h
    exact ⟨a,h,by omega⟩

end Talmud.TheOrphansFineAndItsTiming
