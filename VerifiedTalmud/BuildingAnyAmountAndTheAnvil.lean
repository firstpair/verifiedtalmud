import VerifiedTalmud.Catalog
/-! 12:1:1. The number measures how much was built. Building any amount at all makes one liable, so only nothing built is exempt. The first flag says Rabban Simeon ben Gamliel is followed; the second that the blow is struck during work. He holds such a blow improves the work and makes one liable. -/
namespace Talmud.BuildingAnyAmountAndTheAnvil
open Catalog

def words : List String := ["משנה:", "הַבּוֹנֶה", "כַּמָּה", "יִבְנֶה", "וִיהֵא", "חַיָיב.", "הַבּוֹנֶה", "כָל", "שֶׁהוּא.", "הַמְסַתֵּת", "וְהַמַּכֶּה", "בַפַּטִּישׁ", "וּבַמַּעֲצָד", "הַקּוֹדֵחַ", "כָּל", "שֶׁהוּא", "חַיָיב.", "זֶה", "הַכְּלָל", "כָּל", "הָעוֹשֶׂה", "מְלָאכָה", "וּמְלַאכְתּוֹ", "מִתְקַיֶּמֶת", "בַּשַּׁבָּת", "חַיָיב.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "אַף", "הַמַּכֶּה", "בַקּוּרְנָס", "עַל", "הַסַּדָּן", "בִּשְׁעַת", "מְלָאכָה", "חַיָיב", "מִפְּנֵי", "שֶׁהוּא", "כִמְתַקֵּן", "מְלָאכָה:"]

abbrev builderLiable (amount : Nat) : Prop := 1 ≤ amount
abbrev anvilLiable (followsRabbanSimeon duringWork : Bool) : Bool := followsRabbanSimeon && duringWork

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 26).take 5 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 1).take 8 = ["הַבּוֹנֶה", "כַּמָּה", "יִבְנֶה", "וִיהֵא", "חַיָיב.", "הַבּוֹנֶה", "כָל", "שֶׁהוּא."]) ∧
    (builderLiable k ↔ k ≠ 0) := by
  refine ⟨by decide, ?_⟩
  unfold builderLiable
  omega

theorem consequence (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 31).take 8 = ["אַף", "הַמַּכֶּה", "בַקּוּרְנָס", "עַל", "הַסַּדָּן", "בִּשְׁעַת", "מְלָאכָה", "חַיָיב"]) ∧
    (anvilLiable r true = r ∧ anvilLiable r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BuildingAnyAmountAndTheAnvil
