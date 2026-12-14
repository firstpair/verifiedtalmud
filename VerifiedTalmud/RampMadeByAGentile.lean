import VerifiedTalmud.Catalog
/-! 16:9:1. The first flag marks that the Gentile acted for his own needs and the second that he acted for the Jew. The Gentile built it for himself, not for them. -/
namespace Talmud.RampMadeByAGentile
open Catalog

def words : List String := ["משנה:", "נָכְרִי", "שֶׁהִדְלִיק", "אֶת", "הַנֵּר", "מִשְׁתַּמֵּשׁ", "לְאוֹרוֹ", "יִשְׂרָאֵל.", "וְאִם", "בִּשְׁבִיל", "יִשְׂרָאֵל", "אָסוּר.", "מִילָּא", "מַיִם", "לְהַשְׁקוֹת", "בְּהֶמְתּוֹ", "מַשְׁקֶה", "אַחֲרָיו", "יִשְׂרָאֵל", "וְאִם", "בִּשְׁבִיל", "יִשְׂרָאֵל", "אָסוּר.", "עָשָׂה", "גוֹי", "כֶּבֶשׁ", "לֵירֵד", "בּוֹ", "יוֹרֵד", "אַחֲרָיו", "יִשְׂרָאֵל", "וְאִם", "בִּשְׁבִיל", "יִשְׂרָאֵל", "אָסוּר.", "מַעֲשֶׂה", "בְרַבָּן", "גַּמְלִיאֵל", "וּזְקֵנִים", "שֶׁהָיוּ", "בָאִין", "בִּסְפִינָה", "וְעָשָׂה", "גוֹי", "כֶּבֶשׁ", "לֵירֵד", "בּוֹ", "וְיָרְדוּ", "בוֹ", "זְקֵנִים:"]

abbrev mayUse (forHimself forJew : Bool) := forHimself && !forJew

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 37).take 1 = ["גַּמְלִיאֵל"]) else
  false

theorem textualCase (g j : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 1).take 7 = ["נָכְרִי", "שֶׁהִדְלִיק", "אֶת", "הַנֵּר", "מִשְׁתַּמֵּשׁ", "לְאוֹרוֹ", "יִשְׂרָאֵל."]) ∧
    (mayUse g j = true ↔ g = true ∧ j = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases j <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 42).take 8 = ["וְעָשָׂה", "גוֹי", "כֶּבֶשׁ", "לֵירֵד", "בּוֹ", "וְיָרְדוּ", "בוֹ", "זְקֵנִים:"]) ∧
    (mayUse g false = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RampMadeByAGentile
