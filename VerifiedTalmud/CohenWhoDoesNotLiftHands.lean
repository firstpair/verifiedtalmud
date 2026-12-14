import VerifiedTalmud.Catalog
/-! 7:1:11. The first flag marks a Cohen standing in the synagogue, the second that he lifts his hands. Rebbi Yose is taken as rabbi-yose-b-zevida (the project’s convention). Gabilah, Rebbi Aḥa and Rebbi Eliezer are left unnamed. Rebbi Aḥa denies having taught it; the inference that the positive commandment overrides the prohibition is rejected. -/
namespace Talmud.CohenWhoDoesNotLiftHands
open Catalog

def words : List String := ["מַהוּ", "שֶׁיִּטָּמֵא", "כֹּהֵן", "גָּדוֹל", "לִנְשִׂיאוּת", "כַּפָּיִם.", "גַּבִּילָה", "אֲחוֹי", "דְרִבִּי", "בָּא", "בַּר", "כֹּהֵן", "אָמַר", "קוֹמֵי", "רִבִּי", "יוֹסֵה", "בְשֵׁם", "רִבִּי", "אָחָא.", "מִטָּמֵא", "הוּא", "כֹהֵן", "לִנְשִׂיאוּת", "כַּפָּיִם.", "שָׁמַע", "רִבִּי", "אָחָא", "וְאָמַר.", "אֲנָא", "לָא", "אֲמָרִית", "לֵיהּ", "כְּלוּם.", "חָזַר", "וָמַר.", "אוֹ", "דִילְמָא", "לָא", "שָׁמַע", "מִינִּי", "אֶלָּא", "כְיַי", "דָמַר", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "בְשֵׁם", "רִבִּי", "אֶלִיעֶזֶר.", "כָּל", "כֹּהֵן", "שֶׁעוֹמֵד", "בַּכְּנֶסֶת", "וְאֵינוֹ", "נוֹשֵׂא", "אֶת", "כַּפָּיו", "עוֹבֵר", "בַּעֲשֵׂה.", "וְסָבַר", "מֵימַר", "שֶׁמִּצְוַת", "עֲשֵׂה", "דוֹחָה", "לְמִצְוַת", "לֹא", "תַעֲשֶׂה.", "אֲנָא", "לָא", "אֲמָרִי", "לֵיהּ.", "אַיְיתוּנֵיהּ", "וַאֲנָא", "מַלְקֵי", "לֵיהּ."]

abbrev transgresses (inSynagogue lifts : Bool) := inSynagogue && !lifts
abbrev mayDefile (positiveOverrides isCohen : Bool) := positiveOverrides && isCohen

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-cohen» then decide ((words.drop 9).take 3 = ["בָּא", "בַּר", "כֹּהֵן"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 14).take 2 = ["רִבִּי", "יוֹסֵה"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 43).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rebbi-abba-b-cohen» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 50).take 10 = ["כָּל", "כֹּהֵן", "שֶׁעוֹמֵד", "בַּכְּנֶסֶת", "וְאֵינוֹ", "נוֹשֵׂא", "אֶת", "כַּפָּיו", "עוֹבֵר", "בַּעֲשֵׂה."]) ∧
    (transgresses true l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rebbi-abba-b-cohen» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 68).take 4 = ["אֲנָא", "לָא", "אֲמָרִי", "לֵיהּ."]) ∧
    (mayDefile false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CohenWhoDoesNotLiftHands
