import VerifiedTalmud.Catalog
/-! 3:4:2. One sinner like Zimri in his generation, and twenty-four thousand fell. Count the Zimris of the present generation. With more than one, the toll would exceed that of his day. Rebbi Ḥanina in Sepphoris is taken to be Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.OneZimriAndTwentyFourThousand
open Catalog

def words : List String := ["הלכה:", "מוֹתְנָא", "הֲוָה", "בְצִיפּוֹרִין.", "לֹא", "הֲוָה", "עֲלִיל", "גַּו", "אִשְׁקָקָה", "דַהֲוָה", "רִבִּי", "חֲנִינָה", "שְׁרֵי", "בְגַוֵּיהּ.", "וַהֲווֹן", "צִיפּוֹרָאֵיי", "אָמְרִין.", "מָה", "הַהֵן", "סַבָּא", "בֵינְכִי", "וִיתָב", "שְׁלֵם", "הוּא", "וּשְׁכוּנְתֵיהּ", "וּמְדִינְתָא", "אָזְלָא", "בְבָאִישׁוּת.", "עָאַל", "וַאֲמַר", "קוֹמֵיהוֹן.", "זִמְרִי", "אֶחָד", "הָיָה", "בְדוֹרוֹ", "וְנָפְלוּ", "מִיִּשְׂרָאֵל", "עֶשְׂרִים", "וְאַרְבָּעָה", "אֶלֶף.", "וְאָנוּ", "כַמָּה", "זִמְרִי", "יֵשׁ", "בְדוֹרֵינוּ", "וְאַתֵּם", "מִתְרַעֲמִין."]

abbrev fallen (zimris : Nat) : Nat := zimris * 24000

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 9).take 3 = ["דַהֲוָה", "רִבִּי", "חֲנִינָה"]) else
  if p = «zimri» then decide ((words.drop 31).take 3 = ["זִמְרִי", "אֶחָד", "הָיָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «zimri» = true ∧
     (words.drop 31).take 9 = ["זִמְרִי", "אֶחָד", "הָיָה", "בְדוֹרוֹ", "וְנָפְלוּ", "מִיִּשְׂרָאֵל", "עֶשְׂרִים", "וְאַרְבָּעָה", "אֶלֶף."]) ∧
    (fallen 1 = 24000) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «zimri» = true ∧
     (words.drop 40).take 5 = ["וְאָנוּ", "כַמָּה", "זִמְרִי", "יֵשׁ", "בְדוֹרֵינוּ"]) ∧
    (n > 1 → fallen n > fallen 1) := by
  refine ⟨by decide, ?_⟩
  intro h
  unfold fallen
  omega

end Talmud.OneZimriAndTwentyFourThousand
