import VerifiedTalmud.Catalog
/-! 8:1:3. The son, although reason would choose the daughter. Flags: son, minor, stealing from his parents. Rebbi Yasa is identified with the catalog’s Rabbi Assi, as in earlier modules. The one who steals from his father and mother, not from others: reason would say the opposite, which shows these rules are the King’s decrees. -/
namespace Talmud.TheKingsDecreesReversed
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יָסָא.", "כָּל", "אִילֵּין", "מִילַּיָיא", "לָא", "מִסְתַּבְּרִין", "דְּלָא", "חִילּוּפִין.", "תַּנֵּי.", "תֵּדַע", "לָךְ", "שֶׁהוּא", "כֵן.", "מִי", "הָיָה", "בְדִין", "שֶׁיְּהֵא", "חַיָיב", "הַבֵּן", "אוֹ", "הַבַּת.", "הֲוֵי", "אוֹמֵר.", "הַבַּת.", "וּפָטְרָה", "הַתּוֹרָה", "אֶת", "הַבַּת", "וְחִיְיבָה", "אֶת", "הַבֵּן.", "מִי", "הָיָה", "בְדִין", "שֶׁיְּהֵא", "חַיָיב", "קָטוֹן", "אוֹ", "גָדוֹל.", "הֲוֵי", "אוֹמֵר.", "גָּדוֹל.", "פָּטְרָה", "הַתּוֹרָה", "אֶת", "הַגָּדוֹל", "וְחִיְיבָה", "אֶת", "הַקָּטָן.", "מִי", "הָיָה", "בְדִין", "שֶׁיְּהֵא", "חַיָיב", "הַגּוֹנֵב", "מִשֶׁלַּאֲחֵרִים", "אוֹ", "הַגּוֹנֵב", "מִשֶׁלְּאָבִיו", "וְאִמּוֹ.", "הֲוֵי", "אוֹמֵר.", "הַגּוֹנֵב", "מִשֶׁלַּאֲחֵרִים.", "פָּטְרָה", "הַתּוֹרָה", "הַגּוֹנֵב", "מִשֶׁלַּאֲחֵרִים", "וְחִיְיבָה", "הַגּוֹנֵב", "מִשֶׁלְּאָבִיו", "וְאִמּוֹ.", "לְלַמְּדָךְ", "שֶׁכּוּלָּן", "אֵינָן", "אֶלָּא", "בִגְזֵירַת", "מֶלֶךְ."]

abbrev torahGuilty (son minor fromParents : Bool) : Bool := son && minor && fromParents

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 1).take 2 = ["רִבִּי", "יָסָא."]) else
  false

theorem textualCase (m p : Bool) :
    (inPassage «rabbi-assi» = true ∧
     (words.drop 26).take 7 = ["וּפָטְרָה", "הַתּוֹרָה", "אֶת", "הַבַּת", "וְחִיְיבָה", "אֶת", "הַבֵּן."]) ∧
    (torahGuilty false m p = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-assi» = true ∧
     (words.drop 70).take 4 = ["וְחִיְיבָה", "הַגּוֹנֵב", "מִשֶׁלְּאָבִיו", "וְאִמּוֹ."]) ∧
    (torahGuilty true true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheKingsDecreesReversed
