import VerifiedTalmud.Catalog
/-! 5:4:5. Rabbi Yishmael son of Rabbi Yose told the Cutheans that they bow to the images under the mountain. He heard them plan to rise early and understood that they meant to kill him. -/
namespace Talmud.CutheansAtNeapolis
open Catalog

def words : List String := ["רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי", "אֲזַל", "לְהָדָא", "נֵיַּפּוֹלִיס.", "אֲתוּן", "כּוּתַיָיא", "לְגַבֵּיהּ.", "אֲמַר", "לוֹן.", "אֲנָא", "מַחְמִי", "לְכוֹן", "דְּלֵית", "אַתּוֹן", "סָגְדִין", "לַאֲהֵין", "טוּרָא", "אֶלָּא", "לְצַלְמַיָיא", "דִתְחוּתוֹי.", "דִּכְתִיב", "וַיִּטְמוֹן", "אוֹתָם", "יַעֲקֹב", "תַּחַת", "הָאֵלָה", "אֲשֶׁר", "עִם", "שְׁכֶם.", "שְׁמַע", "קָלִין", "אָמְרִין.", "נִקְרוֹץ", "נִסְדַּר", "לְאִילֵּין", "כּוּבַּיָיא.", "וִידַע", "דְּאִינּוּן", "בָעוּ", "מִיקְטְלוּנֵיהּ.", "וּקְרַץ", "וּנְפַק", "לֵיהּ."]

abbrev hidBy (place : String) : Option Person := if place = "שכם" then some «jacob» else none
abbrev leftEarly (heardPlot understood : Bool) := heardPlot && understood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 0).take 4 = ["רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי"]) else
  if p = «jacob» then decide ((words.drop 26).take 1 = ["יַעֲקֹב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 24).take 8 = ["וַיִּטְמוֹן", "אוֹתָם", "יַעֲקֹב", "תַּחַת", "הָאֵלָה", "אֲשֶׁר", "עִם", "שְׁכֶם."]) ∧
    (hidBy "שכם" = some «jacob») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 39).take 4 = ["וִידַע", "דְּאִינּוּן", "בָעוּ", "מִיקְטְלוּנֵיהּ."] ∧
     (words.drop 43).take 3 = ["וּקְרַץ", "וּנְפַק", "לֵיהּ."]) ∧
    (leftEarly true u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.CutheansAtNeapolis
