import VerifiedTalmud.Catalog
/-! 5:4:1. The opening rule follows one of two local customs. Raising first postpones immediate division. The two examples concern a calf and a foal. This separate teaching concerns valuation with the mother. -/
namespace Talmud.DividingOrRaisingTheYoung
open Catalog

def words : List String := ["משנה:", "שָׁמִין", "פָּרָה", "וַחֲמוֹר", "וְכָל", "דָּבָר", "שֶׁדַּרְכּוֹ", "לַעֲשׂוֹת", "וְלֶאֱכוֹל.", "מָקוֹם", "שֶׁנָּהֲגוּ", "לַחֲלוֹק", "אֶת", "הַוְולָדוֹת", "מִיַּד", "חוֹלְקִין", "מָקוֹם", "שֶׁנָּהֲגוּ", "לְגַדֵּל", "יְגַדְּלוּ.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "שָׁמִין", "עֵגֶל", "עַל", "אִמּוֹ", "וּסְיָיח", "עִם", "אִמּוֹ", "וּמַפְרִין", "עַל", "שָׂדֵהוּ", "וְאֵינוֹ", "חוֹשֵׁשׁ", "מִשּׁוּם", "רִיבִּית."]

inductive Young where | calf | foal deriving DecidableEq
abbrev divideNow (raiseLocally : Bool) := !raiseLocally
abbrev withMother := [Young.calf,.foal]

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 20).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 9).take 11 = ["מָקוֹם", "שֶׁנָּהֲגוּ", "לַחֲלוֹק", "אֶת", "הַוְולָדוֹת", "מִיַּד", "חוֹלְקִין", "מָקוֹם", "שֶׁנָּהֲגוּ", "לְגַדֵּל", "יְגַדְּלוּ."]) ∧
    (divideNow c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 25).take 7 = ["שָׁמִין", "עֵגֶל", "עַל", "אִמּוֹ", "וּסְיָיח", "עִם", "אִמּוֹ"]) ∧
    (Young.calf ∈ withMother ∧ Young.foal ∈ withMother ∧ withMother.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DividingOrRaisingTheYoung
