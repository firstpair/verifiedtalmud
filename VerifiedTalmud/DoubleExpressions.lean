import VerifiedTalmud.Catalog
/-! 19:2:2. Akiva and Yishmael read doubled verbal forms differently. Compare the wording of the conclusions after the first and second arguments. -/
namespace Talmud.DoubleExpressions
open Catalog

def words : List String := ["הלכה:", "הִמּוֹל", "יִמּוֹל.", "מִיכָּן", "לִשְׁנֵי", "מִילוֹת.", "אַחַת", "לְמִילָה", "וְאַחַת", "לִפְרִיעָה.", "אַחַת", "לְמִילָה", "וְאַחַת", "לְצִיצִים.", "עַד", "כְּדוֹן", "כְּרִבִּי", "עֲקִיבָה", "דוּ", "אָמַר.", "לְשׂוֹנוֹת", "רִיבּוּיִין", "הֵן.", "כְּרִבִּי", "יִשְׁמָעֵאל", "דוּ", "אָמַר.", "לְשׂוֹנוֹת", "כְּפוּלוֹת", "הֵן.", "הַתּוֹרָה", "דִבְּרָה", "כְדַרְכָּהּ.", "הָלוֹךְ", "הָלַכְתָּ.", "נִכְסֹף", "נִכְסַפְתָּ.", "גֻנֹּב", "גֻּנַּבְתָּ.", "מְנָן", "לֵיהּ.", "אָמַר", "רִבִּי", "יוּדָה", "בֶּן", "פָּזִי.", "אָז", "אָמְרָה", "חֲתַן", "דָּמִים", "לַמּוּלוֹת.", "מִיכָּן", "לִשְׁנֵי", "מִילוֹת."]

def account (p : Person) :=
  if p = «rabbi-akiva» then (words.drop 3).take 3 else if p = «rabbi-yishmael-b-elisha» then (words.drop 51).take 3 else []
def reason (p : Person) :=
  if p = «rabbi-akiva» then (words.drop 20).take 3 else if p = «rabbi-yishmael-b-elisha» then (words.drop 27).take 3 else []
theorem distinction : reason «rabbi-akiva» ≠ reason «rabbi-yishmael-b-elisha» ∧ account «rabbi-akiva» = account «rabbi-yishmael-b-elisha» ∧ (account «rabbi-yishmael-b-elisha»).length = 3 := by decide
theorem center : ((List.range 3).filter (fun i => (reason «rabbi-akiva»)[i]? != (reason «rabbi-yishmael-b-elisha»)[i]?)) = [1] := by decide

end Talmud.DoubleExpressions
