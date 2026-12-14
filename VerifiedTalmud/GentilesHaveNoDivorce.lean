import VerifiedTalmud.Catalog
/-! 1:1:16. The first flag says the divorce was valid as a Jewish divorce, the second that she married another in between. Gentiles have no divorce in this sense, so the verse barring return does not apply. Rebbi permitted the case; the bar applies only to a Jewish divorce followed by another marriage. -/
namespace Talmud.GentilesHaveNoDivorce
open Catalog

def words : List String := ["מִילְּתֵיהּ", "דְּרִבִּי", "חִיָיה", "רֹבָה", "אָמְרָה.", "גּוֹיִם", "אֵין", "לָהֶן", "גֵּירוּשִׁין.", "דְּתַנֵּי", "רִבִּי", "חִיָיה", "כֵן.", "גּוֹי", "שֶׁגֵּירַשׁ", "אֶת", "אִשְׁתּוֹ", "וְהָלְכָה", "וְנִישֵּׂאת", "לְאַחֵר", "וְגֵירְשָׁהּ", "וְאַחַר", "כָּךְ", "נִתְגַּיְירוּ", "שְׁנִיהֶן.", "אֵנִי", "קוֹרֵא", "עָלֶיהָ", "לֹא", "יוּכַל", "בַּעֲלָהּ", "הָרִאשׁוֹן", "אֲשֶׁר", "שִׁלְּחָהּ", "לָשׁוּב", "לְקַחְתַּהּ.", "וְתַנֵּי", "כֵן.", "מַעֲשֶׂה", "בָא", "לִפְנֵי", "רִבִּי", "וְהִכְשִׁיר."]

abbrev barredReturn (jewishDivorce remarried : Bool) : Bool := jewishDivorce && remarried

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 3 = ["דְּרִבִּי", "חִיָיה", "רֹבָה"]) else
  if p = «rabi» then decide ((words.drop 41).take 2 = ["רִבִּי", "וְהִכְשִׁיר."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 5).take 4 = ["גּוֹיִם", "אֵין", "לָהֶן", "גֵּירוּשִׁין."]) ∧
    (barredReturn false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 38).take 5 = ["מַעֲשֶׂה", "בָא", "לִפְנֵי", "רִבִּי", "וְהִכְשִׁיר."]) ∧
    (barredReturn a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GentilesHaveNoDivorce
