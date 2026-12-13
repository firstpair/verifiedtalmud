import VerifiedTalmud.Catalog
/-! 2:8:10. The monetary part of the quote starts at fifty. In the sequence of ten-unit increases, the offer reaches a hundred exactly on the fifth increase. The last offer doubles the initial monetary component and exceeds each earlier offer. The butcher still refuses, leaving the nonmonetary demand separate. -/
namespace Talmud.ZeiraAndTheButchersPrice
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "כַּד", "סָלַק", "לְהָכָא", "אָזַל", "אַקִּיז", "דָּם.", "אֲזַל", "בָּעֵי", "מִיזְבוֹן", "חָדָא", "לִיטְרָא", "דְקוּפָּד", "מִן", "טַבְּחָא.", "אָמַר", "לֵיהּ", "בְּכַמָּה", "הָדֵין", "לִיטְרְתָא", "אָמַר", "לֵיהּ", "בְּחַמְשִׁין", "מָנַיי", "וְחַד", "קוּרְסָם.", "אָמַר", "לֵיהּ", "סַב", "לָךְ", "שִׁיתִּין", "וְלָא", "קְבִיל", "עִילוֹי.", "סַב", "לָךְ", "שִׁבְעִין", "וְלָא", "קְבִיל", "עִילוֹי.", "סַב", "לָךְ", "תְּמַנִּין.", "סַב", "לָךְ", "תִּשְׁעִין.", "עַד", "דְּמָטָא", "מֵאָה", "וְלָא", "קְבִיל", "עִילוֹי.", "אָמַר", "לֵיהּ", "עֲבִיד", "כְּמִנְהָגָךְ.", "בְּרוּמְשָׁא", "נְחִית", "לְבֵית", "וַועֲדָא.", "אָמַר", "לוֹן", "רַבָּנָן", "מַה", "בִּישׁ", "מִנְהָגָא", "דְהָכָא", "דְּלָא", "אָכִיל", "בַּר", "נַשׁ", "לִיטְרָא", "דְקוּפָּד", "עַד", "דְּמָחוֹ", "לֵיהּ", "חַד", "קוּרְסָם.", "אָמְרִין", "לֵיהּ", "וּמַה", "הוּא", "דֵין.", "אָמַר", "לוֹן", "פַּלָּן", "טַבְּחָא.", "שָׁלְחוּן", "בָּעֵיי", "מֵייתְיתֵיהּ", "וְאַשְׁכְּחוּן", "אֲרוֹנֵיהּ", "נַפְקָא.", "אָמְרִין", "לֵיהּ", "רִבִּי", "כָּל", "הָכִין", "אָמַר", "[לוֹן]", "וְיֵיתֵי", "עָלַיי", "דְּלָא", "כָעַסִּית", "עִילוֹי", "מִי", "סְבָרִת", "דְּמִנְהָגָא", "כֵן."]

def offer (steps : Nat) := 50 + 10*steps

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 23).take 4 = ["בְּחַמְשִׁין", "מָנַיי", "וְחַד", "קוּרְסָם."] ∧
     (words.drop 29).take 3 = ["סַב", "לָךְ", "שִׁיתִּין"] ∧
     (words.drop 35).take 3 = ["סַב", "לָךְ", "שִׁבְעִין"] ∧
     (words.drop 41).take 9 = ["סַב", "לָךְ", "תְּמַנִּין.", "סַב", "לָךְ", "תִּשְׁעִין.", "עַד", "דְּמָטָא", "מֵאָה"]) ∧
    (offer n = 100 ↔ n = 5) := by
  refine ⟨by decide, ?_⟩
  unfold offer
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 47).take 6 = ["עַד", "דְּמָטָא", "מֵאָה", "וְלָא", "קְבִיל", "עִילוֹי."]) ∧
    (n < 5 → offer n < offer 5 ∧ offer 5 = 2 * offer 0) := by
  refine ⟨by decide, ?_⟩
  unfold offer
  omega

end Talmud.ZeiraAndTheButchersPrice
