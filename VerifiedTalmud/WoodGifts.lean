import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Jerusalem Talmud Taanit 4:4:1. Three named houses in Av.
The family head is a key to the house, not a claim of personal attendance. -/
namespace Talmud.WoodGifts
open Catalog

def duty (p : Person) (d : Nat) :=
  (p = «jonadab-the-son-of-rechab» ∧ d = 7) ∨ (p = «senaah-b-benjamin» ∧ d = 10) ∨ (p = «pahat-moab» ∧ d = 20)
def attribution1 : List String := ["משנה:", "זְמַן", "עֲצֵי", "כֹהֲנִים", "וְהָעָם", "תִּשְׁעָה.", "בְּאֶחָד", "בְּנִיסָן", "בְּנֵי", "אָרַח", "בֶּן", "יְהוּדָה.", "בְּעֶשְׂרִים", "בְּתַמּוּז", "בְּנֵי", "דָוִד", "בֶּן", "יְהוּדָה.", "בַּחֲמִשָּׁה", "בְאָב", "בְּנֵי", "פַרְעשׁ", "בֶּן", "יְהוּדָה.", "בְּשִׁבְעָה", "בוֹ", "בְּנֵי", "יוֹנָדָב", "בֶּן", "רֵכָב.", "בַּעֲשָׂרָה", "בוֹ", "בְּנֵי", "סְנָאָה", "בֶן", "בִּנְיָמִין.", "בַּחֲמִשָּׁה", "עָשָׂר", "בּוֹ", "בְּנֵי", "זַתּוּאֵל", "בֶן", "יְהוּדָה", "וְעִמָּהֶם", "כֹּהֲנִים", "וּלְוִיִּם", "וְכָל", "מִי", "שֶׁטָּעָה", "בְשִׁבְטוֹ", "בְּנֵי", "גוֹנְבֵי", "עֱלִי", "בְּנֵי", "קוֹצְעֵי", "קְצִיעוֹת.", "בְּעֶשְׂרִים", "בּוֹ", "בְּנֵי", "פַחַת", "מוֹאָב", "בֶּן", "יְהוּדָה.", "בְּעֶשְׂרִים", "בֶּאֱלוּל", "בְּנֵי", "עָדִין", "בֶּן", "יְהוּדָה.", "בְּאֶחָד", "בְּטֵבֵת", "שָׁבוּ", "בְנֵי", "פַרְעֹשׁ", "שְׁנִיָּה.", "בְּאֶחָד", "בְּטֵבֵת", "לֹא", "הָיָה", "בוֹ", "מַעֲמָד", "שֶׁהָיָה", "בוֹ", "הַלֵּל", "וְקָרְבָּן", "מוּסָף", "וְקֻרְבַּן", "עֵצִים:"]

def participant (p : Person) : Bool :=
  if p = «arah-wood-offerings» then decide ((attribution1.drop 8).take 2 = ["בְּנֵי", "אָרַח"]) else
  if p = «king-david» then decide ((attribution1.drop 14).take 2 = ["בְּנֵי", "דָוִד"]) else
  if p = «parosh-wood-offerings» then decide ((attribution1.drop 20).take 3 = ["בְּנֵי", "פַרְעשׁ", "בֶּן"]) else
  if p = «jonadab-the-son-of-rechab» then decide ((attribution1.drop 26).take 4 = ["בְּנֵי", "יוֹנָדָב", "בֶּן", "רֵכָב."]) else
  if p = «senaah-b-benjamin» then decide ((attribution1.drop 32).take 4 = ["בְּנֵי", "סְנָאָה", "בֶן", "בִּנְיָמִין."]) else
  if p = «zattuel-wood-offerings» then decide ((attribution1.drop 39).take 2 = ["בְּנֵי", "זַתּוּאֵל"]) else
  if p = «pahat-moab» then decide ((attribution1.drop 58).take 3 = ["בְּנֵי", "פַחַת", "מוֹאָב"]) else
  if p = «adin-wood-offerings» then decide ((attribution1.drop 65).take 2 = ["בְּנֵי", "עָדִין"]) else
  false


inductive Month where | nisan | tammuz | av | elul | tevet deriving DecidableEq
def calendar : List (Month × Nat × Person) :=
  [(.nisan,1,«arah-wood-offerings»),(.tammuz,20,«king-david»),
   (.av,5,«parosh-wood-offerings»),(.av,7,«jonadab-the-son-of-rechab»),
   (.av,10,«senaah-b-benjamin»),(.av,15,«zattuel-wood-offerings»),
   (.av,20,«pahat-moab»),(.elul,20,«adin-wood-offerings»),
   (.tevet,1,«parosh-wood-offerings»)]

def dates (p : Person) : List (Month × Nat) :=
  (calendar.filter fun x => decide (x.2.2 = p)).map fun x => (x.1,x.2.1)

theorem middle (p : Person) (d : Nat) :
    (calendar.length = 9 ∧ (calendar.map fun x => (x.1,x.2.1)).Nodup ∧
     participant «arah-wood-offerings» = true ∧
     participant «king-david» = true ∧
     participant «parosh-wood-offerings» = true ∧
     participant «jonadab-the-son-of-rechab» = true ∧
     participant «senaah-b-benjamin» = true ∧
     participant «zattuel-wood-offerings» = true ∧
     participant «pahat-moab» = true ∧
     participant «adin-wood-offerings» = true) ∧
    (duty p d ∧ 7 < d ∧ d < 20 ↔ p = «senaah-b-benjamin» ∧ d = 10) := by
  refine ⟨by decide, ?_⟩
  unfold duty
  grind
theorem span (a b : Nat) (h : duty «jonadab-the-son-of-rechab» a) (g : duty «pahat-moab» b) : (dates «parosh-wood-offerings» = [(.av,5),(.tevet,1)] ∧
     participant «arah-wood-offerings» = true ∧
     participant «king-david» = true ∧
     participant «parosh-wood-offerings» = true ∧
     participant «jonadab-the-son-of-rechab» = true ∧
     participant «senaah-b-benjamin» = true ∧
     participant «zattuel-wood-offerings» = true ∧
     participant «pahat-moab» = true ∧
     participant «adin-wood-offerings» = true) ∧
    (b = a + 13) := by
  refine ⟨by decide, ?_⟩
  have : «jonadab-the-son-of-rechab» ≠ «pahat-moab» := by decide
  have : «jonadab-the-son-of-rechab» ≠ «senaah-b-benjamin» := by decide
  have : «pahat-moab» ≠ «senaah-b-benjamin» := by decide
  unfold duty at *
  grind
theorem doubleDay (p : Person) (d : Nat) (h : duty p d) :
    ((calendar.filter fun x => decide (x.1 = .av)).length = 5 ∧
     participant «arah-wood-offerings» = true ∧
     participant «king-david» = true ∧
     participant «parosh-wood-offerings» = true ∧
     participant «jonadab-the-son-of-rechab» = true ∧
     participant «senaah-b-benjamin» = true ∧
     participant «zattuel-wood-offerings» = true ∧
     participant «pahat-moab» = true ∧
     participant «adin-wood-offerings» = true) ∧
    (duty «pahat-moab» (2*d) ↔ p = «senaah-b-benjamin») := by
  refine ⟨by decide, ?_⟩
  have : «jonadab-the-son-of-rechab» ≠ «senaah-b-benjamin» := by decide
  have : «pahat-moab» ≠ «senaah-b-benjamin» := by decide
  have : «jonadab-the-son-of-rechab» ≠ «pahat-moab» := by decide
  unfold duty at *
  grind

end Talmud.WoodGifts
