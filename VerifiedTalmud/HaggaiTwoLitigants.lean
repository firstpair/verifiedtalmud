import VerifiedTalmud.Catalog
/-! 6:1:6. Rabbi Ḥaggai’s objection supplies three ways litigants may differ. Varying just one of convert, orphan or widow status defeats a proposed equality condition. Changing the first litigant’s first status always produces a pair of distinct status profiles without changing the number of parties. -/
namespace Talmud.HaggaiTwoLitigants
open Catalog

def words : List String := ["הָתִיב", "רִבִּי", "חַגַּיי", "קוֹמֵי", "רִבִּי", "יוּסֵה.", "וְהָא", "כְתִיב", "וְעָמְדוּ", "שְׁנֵי", "הָאֲנָשִׁים", "אֲשֶׁר", "לָהֶם", "הָרִיב", "לִפְנֵי", "יְי.", "מֵעַתַּה", "אֲנָשִׁים.", "מִיעוּט", "אֲנָשִׁים", "שְׁנַיִם.", "אִם", "כֵּן", "לָמָּה", "נֶאֲמָר", "שְׁנֵי.", "שֶׁיְּהוּ", "שָׁוִין.", "וְהָא", "כְתִיב", "לֹא", "תַטֶּה", "מִשְׁפַּט", "גֵּר", "יָתוֹם.", "וַהֲרֵי", "מָצָאנוּ", "גֵר", "דָּן", "עִם", "מִי", "שֶׁאֵינוֹ", "גֵר.", "יָתוֹם", "דָּן", "עִם", "מִי", "שֶׁאֵינוֹ", "יָתוֹם.", "אַלְמָנָה", "דָּנָה", "עִם", "מִי", "שֶׁאֵינָהּ", "אַלְמָנָה.", "מַה", "תַלְמוּד", "לוֹמַר", "שְׁנֵי.", "אֶלָּא", "מֻפְנִיָיא", "לְהַקִּישׁ", "לִגְזֵירָה", "שָׁוָה.", "נֶאֱמַר", "כָּאן", "שְׁנֵי", "וְנֶאֱמַר", "לְהַלָּן", "שְׁנֵי.", "מַה", "שְׁנֵי", "שֶׁנֶּאֱמַר", "לְהַלָּן", "אֲנָשִׁים", "וְלֹא", "נָשִׁים", "וְלֹא", "קְטַנִּים.", "אַף", "שְׁנֵי", "שֶׁנֶּאֱמַר", "כָּאן", "אֲנָשִׁים", "וְלֹא", "נָשִׁים", "וְלֹא", "קְטַנִּים.", "הֲרֵי", "לָמַדְנוּ", "שֶׁאֵין", "הָאִשָּׁה", "(דָנָה)", "[מֵעִידָה].", "מֵעַתָּה", "אֵין", "הָאִשָּׁה", "(מֵעִידָה)", "[דָנָה]."]

def sameStatus (a b : Bool × Bool × Bool) := a = b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 1).take 2 = ["רִבִּי", "חַגַּיי"]) else
  false

theorem textualCase (g o w : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 37).take 18 = ["גֵר", "דָּן", "עִם", "מִי", "שֶׁאֵינוֹ", "גֵר.", "יָתוֹם", "דָּן", "עִם", "מִי", "שֶׁאֵינוֹ", "יָתוֹם.", "אַלְמָנָה", "דָּנָה", "עִם", "מִי", "שֶׁאֵינָהּ", "אַלְמָנָה."]) ∧
    (¬ sameStatus (true,o,w) (false,o,w) ∧ ¬ sameStatus (g,true,w) (g,false,w) ∧ ¬ sameStatus (g,o,true) (g,o,false)) := by
  refine ⟨by decide, ?_⟩
  simp [sameStatus]

theorem consequence (g o w : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 16).take 12 = ["מֵעַתַּה", "אֲנָשִׁים.", "מִיעוּט", "אֲנָשִׁים", "שְׁנַיִם.", "אִם", "כֵּן", "לָמָּה", "נֶאֲמָר", "שְׁנֵי.", "שֶׁיְּהוּ", "שָׁוִין."]) ∧
    (¬ sameStatus (g,o,w) (!g,o,w)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> simp [sameStatus]

end Talmud.HaggaiTwoLitigants
