import VerifiedTalmud.Catalog
/-! 1:1:29. The first flag stands for the judges, the second for the witnesses. Both must know before Whom they judge or testify. The function gives the king who addressed the judges: Jehoshaphat. -/
namespace Talmud.JudgesKnowBeforeWhomTheyJudge
open Catalog

def words : List String := ["וִיהוּ", "הַדַּיָינִין", "יוֹדְעִין", "אֶת", "מִי", "הֵן", "דָּנִין", "וְלִפְנֵי", "מִי", "הֵן", "דָּנִין.", "וְיִהְיוּ", "הָעֵדִים", "יוֹדְעִין", "אֶת", "מִי", "מֵעִידִין", "וְלִפְנֵי", "מִי", "מֵעִידִין.", "לִפְנֵי", "מִי", "שֶׁאָמַר", "וְהָיָה", "הָעוֹלָם.", "שֶׁנֶּאֱמַר", "וְעָמְדוּ", "שְׁנֵי", "הָאֲנָשִׁים", "אֲשֶׁר", "לָהֶם", "הָרִיב", "לִפְנֵי", "יי", "וְאוֹמֵר", "אֱ‍לֹהִים", "נִצָּב", "בַּעֲדַת", "אֵל.", "וְכֵן", "יְהוֹשָׁפָט", "אוֹמֵר", "לַשּׁוֹפְטִים", "רְאוּ", "מָה", "אַתֶּם", "עוֹשִׂים", "כִּי", "לֹא", "לְאָדָם", "תִּשְׁפְּטוּ", "כִּי", "לַיי.", "וְכִי", "אֶיפְשַׁר", "לְבָשָׂר", "וָדָם", "לָדוּן", "אֶת", "בּוֹרְאוֹ.", "אֶלָּא", "אָמַר", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא.", "אֲנָא", "אָמְרִית", "דִּיהֵא", "לִרְאוּבֵן", "ק׳", "דֵּינָרִים", "וּלְשִׁמְעוֹן", "וְלֹא", "כְלוּם.", "וְאַתְּ", "נוֹטְלָן", "מִזֶּה", "וְנוֹתְנָן", "לָזֶּה.", "עָלַי", "לְשַׁלֵּם", "לוֹ", "וְלִיפָּרַע", "מֵאוֹתוֹ", "הָאִישׁ."]

abbrev mustKnow (judges witnesses : Bool) : Bool := judges || witnesses
abbrev warnedJudges (judges : Bool) : Option Person := if judges then some «yehoshafat» else none

def inPassage (p : Person) : Bool :=
  if p = «yehoshafat» then decide ((words.drop 40).take 1 = ["יְהוֹשָׁפָט"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «yehoshafat» = true ∧
     (words.drop 0).take 7 = ["וִיהוּ", "הַדַּיָינִין", "יוֹדְעִין", "אֶת", "מִי", "הֵן", "דָּנִין"]) ∧
    (mustKnow true w = true ∧ mustKnow false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «yehoshafat» = true ∧
     (words.drop 39).take 4 = ["וְכֵן", "יְהוֹשָׁפָט", "אוֹמֵר", "לַשּׁוֹפְטִים"]) ∧
    (warnedJudges true = some «yehoshafat» ∧ warnedJudges false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgesKnowBeforeWhomTheyJudge
