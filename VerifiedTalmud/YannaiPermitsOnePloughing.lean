import VerifiedTalmud.Catalog
/-! 3:5:8. The first flag marks the government’s oppression, the second that the work is the single first ploughing. Setting up the harrow goes beyond the one ploughing that was permitted. -/
namespace Talmud.YannaiPermitsOnePloughing
open Catalog

def words : List String := ["בָּרִאשׁוֹנָה", "כְּשֶׁהָיְתָה", "הַמַּלְכוּת", "אוֹנֶסֶת", "הוֹרֵי", "רִבִּי", "יַנַּאי", "שֶׁיְּהוּ", "חוֹרְשִׁין", "חֲרִישָׁה", "הָרִאשׁוֹנָה.", "חַד", "מְשׁוֹמָּד", "הֲוָה", "אִיעֲבַר", "בִּשְׁמִיעֲתָא.", "חָמְתוֹן", "רַמְיָין", "קוֹבְעֳתֵיהּ.", "אֲמַר", "לוֹן.", "הַאסְטוּ.", "שָׁרָה", "מררה.", "שָׁרָא", "לְכוֹן", "מִירְמָא", "קוֹבָעַת."]

abbrev permittedWork (oppression firstPloughing : Bool) := oppression && firstPloughing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 5).take 2 = ["רִבִּי", "יַנַּאי"]) else
  false

theorem textualCase (o p : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 4).take 7 = ["הוֹרֵי", "רִבִּי", "יַנַּאי", "שֶׁיְּהוּ", "חוֹרְשִׁין", "חֲרִישָׁה", "הָרִאשׁוֹנָה."]) ∧
    (permittedWork o p = true ↔ (o = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 24).take 4 = ["שָׁרָא", "לְכוֹן", "מִירְמָא", "קוֹבָעַת."]) ∧
    (permittedWork true false = false ∧ permittedWork true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YannaiPermitsOnePloughing
