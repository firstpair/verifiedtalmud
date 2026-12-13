import VerifiedTalmud.Catalog
/-! 5:1:11. Rabbi Abbahu rules out six because of the impure share and four because nothing remains. The only intervening whole number is five, leaving one after four are taken. Using the passage’s own total of ninety-six egg volumes, the sixth share has to be sixteen. The calculation does not generalize this total to other measures. -/
namespace Talmud.AbbahuDoughCalculation
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "אַבָּהוּ", "כָּל", "יָמֵינוּ", "הָיִינוּ", "טוֹעִין", "בָּהּ", "כְּמַקֵּל", "הַזֶּה", "שֶׁל", "סוּמָא", "עַד", "שֶׁלָּמַדְנוּהָ", "מִן", "חֶשְׁבּוֹן", "גֵּיֳמֶטְרִיָּא.", "קַבָּא", "כַּמָּה", "עֲבַד", "עֶשְׂרִין", "וְאַרְבַּע", "בֵּיעִין", "כַּמָּה", "סְאָה", "עָבְדָא", "תִּשְׁעִין", "וְשִׁית", "בֵּיעִין", "שְׁתוּת", "דִּידְהוּ", "שִׁית", "עֶשְׂרֵה.", "אִין", "יְגַבֵּל", "שִׁית", "יֵשׁ", "כָּאן", "בֵּיצָה", "טְמֵאָה.", "וְאִין", "יְגַבֵּל", "אַרְבַּע", "אֵין", "כָּאן", "שִׁייוּר.", "הָא", "כֵּיצַד", "הוּא", "עוֹשֶׂה", "מְגַבֵּל", "חָמֵשׁ", "וְנוֹטֵל", "אַרְבַּע."]

def workable (n : Nat) := 4 < n ∧ n < 6

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 33).take 13 = ["אִין", "יְגַבֵּל", "שִׁית", "יֵשׁ", "כָּאן", "בֵּיצָה", "טְמֵאָה.", "וְאִין", "יְגַבֵּל", "אַרְבַּע", "אֵין", "כָּאן", "שִׁייוּר."] ∧
     (words.drop 50).take 4 = ["מְגַבֵּל", "חָמֵשׁ", "וְנוֹטֵל", "אַרְבַּע."]) ∧
    (workable n ↔ n = 5 ∧ n - 4 = 1) := by
  refine ⟨by decide, ?_⟩
  unfold workable
  omega

theorem consequence (x : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 26).take 7 = ["תִּשְׁעִין", "וְשִׁית", "בֵּיעִין", "שְׁתוּת", "דִּידְהוּ", "שִׁית", "עֶשְׂרֵה."]) ∧
    (6*x = 96 ↔ x = 16) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AbbahuDoughCalculation
