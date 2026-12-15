import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 6:1:21. Rabban Gamliel (as Rebbi Yehudah reports) requires three blessings afterwards, the Sages one. Rebbi Simeon the Pious and Rebbi both agree with Rabban Gamliel. Rabban Gamliel requires a blessing before and after (two), the Sages only before (one). -/
namespace Talmud.SimeonThePiousLikeRebbi
open Catalog

def words : List String := ["אַתְיָא", "דְרִבִּי", "שִׁמְעוֹן", "חֲסִידָא", "כְּרִבִּי", "וְדִבְרֵי", "שְׁנֵיהֶן", "כְּרַבָּן", "גַּמְלִיאֵל.", "דְּתַנִּי", "זֶה", "הַכְּלָל", "שֶׁהָיָה", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "מִשּׁוּם", "רַבָּן", "גַּמְלִיאֵל", "כָּל", "שֶׁהוּא", "מִמִּין", "שִׁבְעָה", "וְאֵינוֹ", "מִמִּין", "דָּגָן", "מִין", "דָּגָן", "וְלֹא", "אָפָאוֹ", "פַּת", "רַבָּן", "גַּמְלִיאֵל", "אוֹמֵר", "מְבָרֵךְ", "לְאַחֲרָיו", "שָׁלֹשׁ", "בְּרָכוֹת.", "וַחֲכָמִים", "אוֹמְרִים", "בְּרָכָה", "אַחַת.", "וְכָל", "שֶׁאֵינוֹ", "מִמִּין", "שִׁבְעָה", "וְלֹא", "מִמִּין", "דָּגָן", "רַבָּן", "גַּמְלִיאֵל", "אוֹמֵר", "מְבָרֵךְ", "לְפָנָיו", "וּלְאַחֲרָיו.", "וַחֲכָמִים", "אוֹמְרִים", "לְפָנֶיהָ", "וְלֹא", "לְאַחֲרֶיהָ."]

abbrev afterBlessings (gamlielView : Bool) : Nat := if gamlielView then 3 else 1
abbrev otherBlessings (gamlielView : Bool) : Nat := if gamlielView then 2 else 1
abbrev withGamliel (p : Person) : Bool := decide (p = «rabbi-shimon-hasida») || decide (p = «rabi»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-hasida» then decide ((words.drop 1).take 3 = ["דְרִבִּי", "שִׁמְעוֹן", "חֲסִידָא"]) else
  if p = «rabi» then decide ((words.drop 4).take 1 = ["כְּרִבִּי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  if p = «rabban-gamliel» then decide ((words.drop 17).take 2 = ["רַבָּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-hasida» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 34).take 3 = ["מְבָרֵךְ", "לְאַחֲרָיו", "שָׁלֹשׁ"]) ∧
    (afterBlessings true = 3 ∧ afterBlessings false = 1 ∧ withGamliel «rabbi-shimon-hasida» = true ∧ withGamliel «rabi» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-hasida» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 57).take 3 = ["לְפָנֶיהָ", "וְלֹא", "לְאַחֲרֶיהָ."]) ∧
    (otherBlessings true = 2 ∧ otherBlessings false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SimeonThePiousLikeRebbi
