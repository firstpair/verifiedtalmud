import VerifiedTalmud.Catalog
import VerifiedTalmud.BarrelShares
/-! 8:9:1. Apply the twenty and ten dinar prices in Yirmeya’s question to Zeira. The equal counts give equal values only for empty lots. For either set of siblings distinguish a common estate charge from a completed gift of the father. A gift does not create a fresh claim against the estate. Record only the stated exception for a daughter supported from sons’ shares, holding other entitlements outside the comparison. -/
namespace Talmud.EqualSharesAndPriorGifts
open Catalog

def words : List String := ["משנה:", "הִנִּיחַ", "בָּנִים", "גְּדוֹלִים", "וּקְטַנִּים", "אֵין", "הַגְּדוֹלִים", "מִתְפַּרְנְסִין", "עַל", "הַקְּטַנִּים", "וְלֹא", "הַקְּטַנִּים", "נִיזּוֹנִין", "עַל", "הַגְּדוֹלִים", "אֶלָּא", "חוֹלְקִין", "בְּשָׁוֶה.", "נָשְׂאוּ", "גְדוֹלִים", "יִשְׂאוּ", "קְטַנִּים.", "וְאִם", "אָמְרוּ", "הַקְּטַנִּים", "הֲרֵי", "אָנוּ", "נוֹשְׂאִין", "כְּדֶרֶךְ", "שֶׁנְּשָׂאתֶם", "אַתֶּם", "אֵין", "שׁוֹמְעִין", "לָהֶן", "אֶלָּא", "מַה", "שֶׁנָּתַן", "לָהֶם", "אֲבִיהֶם", "נָתַן.", "הִנִּיחַ", "בָּנוֹת", "גְּדוֹלוֹת", "וּקְטַנּוֹת", "אֵין", "הַגְּדוֹלוֹת", "מִתְפַּרְנְסוֹת", "עַל", "הַקְּטַנּוֹת", "וְלֹא", "הַקְּטַנּוֹת", "נִיזּוֹנוֹת", "עַל", "הַגְּדוֹלוֹת", "אֶלָּא", "חוֹלְקוֹת", "בְּשָׁוֶה.", "נִישְׂאוּ", "גְדוֹלוֹת", "יִשְׂאוּ", "הַקְּטַנּוֹת.", "וְאִם", "אָמְרוּ", "הַקְּטַנּוֹת", "הֲרֵי", "אָנוּ", "נוֹשְׂאִים", "כְּדֶרֶךְ", "שֶׁנְּשָׂאתֶם", "אַתֶּם", "אֵין", "שׁוֹמְעִין", "לָהֶן.", "זֶה", "חוֹמֶר", "בַּבָּנוֹת", "מִבַּבָּנִים", "שֶׁהַבָּנוֹת", "נִיזּוֹנוֹת", "עַל", "הַבָּנִים", "וְאֵינָן", "נִיזּוֹנוֹת", "עַל", "הַבָּנוֹת."]
def context8s9p2 : List String := ["הלכה:", "הִנִּיחַ", "בָּנִים", "גְּדוֹלִים", "וּקְטַנִּים", "כול׳.", "רִבִּי", "יִרְמְיָה", "בָּעָא", "קוֹמֵי", "רִבִּי", "זֵירָא.", "נָסְבִין", "רַבְרְבַיָיא", "מֵאָה", "גְרָבִין", "וְאִינּוּן", "טָבִין", "עֶשְׂרִים", "דֵּינָרִין.", "נָסְבִין", "זְעִירַיָיא", "מֵאָה", "גְרָבִין", "דִּינּוּן", "טָבִין", "עֲשָׂרָה", "דֵּינָרִין.", "אֲמַר", "לֵיהּ.", "כְּמַה", "דִּנְסַבִּין", "אִילֵּין", "יִסְבּוֹן", "אִילֵּין."]


def claim (fromEstate paidByFather : Bool) := fromEstate && !paidByFather
def maintenance (daughter chargedToSons : Bool) := daughter && chargedToSons

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context8s9p2.drop 6).take 3 = ["רִבִּי", "יִרְמְיָה", "בָּעָא"]) else
  if p = «rav-zera» then decide ((context8s9p2.drop 9).take 3 = ["קוֹמֵי", "רִבִּי", "זֵירָא."]) else
  false

theorem equalValue (n x y : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 15).take 3 = ["אֶלָּא", "חוֹלְקִין", "בְּשָׁוֶה."] ∧
     (words.drop 54).take 3 = ["אֶלָּא", "חוֹלְקוֹת", "בְּשָׁוֶה."]) ∧
    (BarrelShares.proposal «rabbi-yirmeyah» «rav-zera» n n x y → (x = y ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  intro h
  rw [BarrelShares.equalValue n n x y h]
  omega

theorem marriageExpenses (e : Bool) :
    ((words.drop 18).take 4 = ["נָשְׂאוּ", "גְדוֹלִים", "יִשְׂאוּ", "קְטַנִּים."] ∧
     (words.drop 35).take 5 = ["מַה", "שֶׁנָּתַן", "לָהֶם", "אֲבִיהֶם", "נָתַן."] ∧
     (words.drop 57).take 4 = ["נִישְׂאוּ", "גְדוֹלוֹת", "יִשְׂאוּ", "הַקְּטַנּוֹת."]) ∧
    (claim e false ≠ claim e true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem maintenanceSource (d s : Bool) :
    ((words.drop 77).take 8 = ["שֶׁהַבָּנוֹת", "נִיזּוֹנוֹת", "עַל", "הַבָּנִים", "וְאֵינָן", "נִיזּוֹנוֹת", "עַל", "הַבָּנוֹת."]) ∧
    (maintenance d s ≠ maintenance d false ↔ d = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.EqualSharesAndPriorGifts
