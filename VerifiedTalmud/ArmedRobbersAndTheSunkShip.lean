import VerifiedTalmud.Catalog
/-! 2:1:3. The flags record a paid keeper and a loss by force. The same flags: stolen means by an armed robber, lost means as when his ship sank at sea. Rav Abba is not linked; Rabbi Yusta son of Rabbi Simon ties the mishna to the view on the withdrawal. -/
namespace Talmud.ArmedRobbersAndTheSunkShip
open Catalog

def words : List String := ["מַתְנִיתָא", "בִתְקֵלִין", "חַדְּתִין.", "אֲבָל", "בִּתְקֵלִין", "עַתִּיקִין", "לָא", "בְדָא.", "וְתַנֵּי", "כֵן.", "עַתִּיקִין", "בַּמִּקְדָּשׁ.", "אֵין", "עַתִּיקִין", "בַּמְּדִינָה.", "מַתְנִיתָא", "בִשׁוֹמֵר", "חִנָּם.", "אֲבָל", "בְּשׁוֹמֵר", "שָׂכָר", "לֹא", "בְדָא.", "אָמַר", "רַב", "אַבָּא.", "וַאֲפִילוּ", "תֵימַר", "בְּשׁוֹמֵר", "שָׂכָר.", "נִגְנְבוּ.", "בְּלֵיסְטֵיס", "מְזוּיָין.", "אָבְדוּ.", "כְּמִי", "שֶׁטָּבְעָה", "סְפִינָּתוֹ", "בַיָּם.", "אָמַר", "רִבִּי", "יוּסְטָא", "בֵּירִבִּי", "סִימוֹן.", "אַתְיָיא", "כְּמָאן", "דְּאָמַר.", "תּוֹרְמִין", "עַל", "הַגָּבוּי", "וְעַל", "הֶעָתִיד", "לְהִיגָּבוֹת.", "בְּרַם", "כְּמָאן", "דְּאָמַר.", "אֵין", "תּוֹרְמִין", "לֹא", "עַל", "הַגָּבוּי", "וְלֹא", "עַל", "הַמְמוּשְׁכָּן.", "לֹא", "בְדָא."]

abbrev swearsAndIsQuit (paidKeeper lossByForce : Bool) := !paidKeeper || lossByForce

def inPassage (p : Person) : Bool :=
  if p = «rebbi-justus-b-rebbi-simon» then decide ((words.drop 39).take 4 = ["רִבִּי", "יוּסְטָא", "בֵּירִבִּי", "סִימוֹן."]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rebbi-justus-b-rebbi-simon» = true ∧
     (words.drop 15).take 8 = ["מַתְנִיתָא", "בִשׁוֹמֵר", "חִנָּם.", "אֲבָל", "בְּשׁוֹמֵר", "שָׂכָר", "לֹא", "בְדָא."]) ∧
    (swearsAndIsQuit false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rebbi-justus-b-rebbi-simon» = true ∧
     (words.drop 30).take 8 = ["נִגְנְבוּ.", "בְּלֵיסְטֵיס", "מְזוּיָין.", "אָבְדוּ.", "כְּמִי", "שֶׁטָּבְעָה", "סְפִינָּתוֹ", "בַיָּם."]) ∧
    (swearsAndIsQuit true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ArmedRobbersAndTheSunkShip
