import VerifiedTalmud.Catalog
/-! 3:4:7. Rebbi Aha (Rav Aha in the English) decreed thirteen fast days without rain. The function gives the number of fasts a Sage decreed in this story. He said Heaven would perform wonders and the year succeed but the mocker would not live; both came true. The first flag marks the wonders, the second the Samaritan’s death. -/
namespace Talmud.ThirteenFastsAndTheSamaritan
open Catalog

def words : List String := ["רִבִּי", "אָחָא", "עֲבַד", "תְּלַת", "עֶשְׂרֵה", "תַעֲנִיָין", "וְלָא", "נְחַת", "מִיטְרָא.", "מִי", "עֲלִיל", "פְגַע", "בֵּיהּ", "חַד", "כּוּתַיי.", "אֲמַר", "לֵיהּ.", "רִבִּי.", "רִבִּי.", "עֲצוֹר", "גּוּלְתָךְ", "מִן", "מִיטְרָא.", "אֲמַר", "לֵיהּ.", "חַיָיו", "דְּהַהוּא", "גַבְרָא.", "שְׁמַיָיא", "מֵיעֲבַד", "נִיסִּין", "וְשַׁתָּא", "מַצְלְחָא", "וְהַהוּא", "גַבְרָא", "לֵית", "הוּא", "מֵיחִי.", "וְעָבְדוּן", "שְׁמַיָּא", "נִיסִּין", "וְאַצְלַחַת", "שַׁתָּא", "וּמִית", "הַהוּא", "כּוּתַּיָיא.", "וַהֲווֹן", "כָּל", "עַמָּא", "אָמְרִין.", "אַיְתוּן", "חָמוּן", "פּוֹרִין", "דְּשֶׁמֶשׁ."]

abbrev fastsBy (p : Person) : Nat := if p = «rav-aha» then 13 else 0
abbrev fulfilled (wonders samaritanDies : Bool) : Bool := wonders && samaritanDies

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 0).take 2 = ["רִבִּי", "אָחָא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha» = true ∧
     (words.drop 0).take 6 = ["רִבִּי", "אָחָא", "עֲבַד", "תְּלַת", "עֶשְׂרֵה", "תַעֲנִיָין"]) ∧
    (fastsBy «rav-aha» = 13) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w d : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 38).take 8 = ["וְעָבְדוּן", "שְׁמַיָּא", "נִיסִּין", "וְאַצְלַחַת", "שַׁתָּא", "וּמִית", "הַהוּא", "כּוּתַּיָיא."]) ∧
    (fulfilled w d = (w && d)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

end Talmud.ThirteenFastsAndTheSamaritan
