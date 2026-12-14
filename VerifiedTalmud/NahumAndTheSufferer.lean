import VerifiedTalmud.Catalog
/-! 8:8:12. Count eyes, hands and feet once each. Count the visitor’s lament and the reply once each. -/
namespace Talmud.NahumAndTheSufferer
open Catalog

def words : List String := ["נָחוּם", "אִישׁ", "גַּם", "זוּ", "הָיָה", "מוֹלִיךְ", "דּוֹרוֹן", "לְבֵית", "חָמוֹי", "פָּגַע", "בֵּיהּ", "מוּכֶּה", "שְחִין", "אֶחָד", "אָמַר", "לוֹ", "זְכֵה", "עִמִּי", "מִמָּה", "דְּאִית", "גַּבָּךְ.", "אָמַר", "לֵיהּ", "מִיחְזָר", "חָזַר", "וְאַשְׁכְּחֵיהּ", "מֵית.", "וַהֲוָה", "אֲמַר", "לְקַבְּלֵיהּ", "עֵיינֵיהּ", "דְּחָמוּנָךְ", "וְלָא", "יְהָבוּן", "לָךְ", "יִסְתַּמְּיָין.", "יָדֵיהּ", "דְּלָא", "פָשְׁטָן", "מִיתֵּן", "לָךְ", "יִתְקַטְּעוּן.", "רַגְלָיָיא", "דְּלָא", "רְהָטִין", "מִיתֵּן", "לָךְ", "יִתְבְּרָן.", "וּמָטָתֵיהּ", "כֵּן.", "סְלִיק", "לְגַבֵּיהּ", "רִבִּי", "עֲקִיבָה", "אָמַר", "לֵיהּ", "אֵי", "לִי", "שֶׁאֲנִי", "רוֹאֶה", "אוֹתָךְ", "כֵּן.", "אָמַר", "לֵיהּ", "אוֹי", "לִי", "שֶׁאֵינִי", "רוֹאֶה", "אוֹתָךְ", "כֵּן.", "אָמַר", "לֵיהּ", "מַה", "אַתְּ", "מְקַלְּלֵינִי.", "אָמַר", "לֵיהּ", "וּמַה", "אַתְּ", "מְבָעֵט", "בְּיִיסּוּרִין."]

def inPassage (p : Person) : Bool :=
  if p = «nahum-of-gamzo» then decide ((words.drop 0).take 4 = ["נָחוּם", "אִישׁ", "גַּם", "זוּ"]) else
  if p = «rabbi-akiva» then decide ((words.drop 53).take 1 = ["עֲקִיבָה"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «nahum-of-gamzo» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 30).take 2 = ["עֵיינֵיהּ", "דְּחָמוּנָךְ"] ∧
     (words.drop 36).take 3 = ["יָדֵיהּ", "דְּלָא", "פָשְׁטָן"] ∧
     (words.drop 42).take 3 = ["רַגְלָיָיא", "דְּלָא", "רְהָטִין"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «nahum-of-gamzo» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 56).take 6 = ["אֵי", "לִי", "שֶׁאֲנִי", "רוֹאֶה", "אוֹתָךְ", "כֵּן."] ∧
     (words.drop 64).take 6 = ["אוֹי", "לִי", "שֶׁאֵינִי", "רוֹאֶה", "אוֹתָךְ", "כֵּן."]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NahumAndTheSufferer
