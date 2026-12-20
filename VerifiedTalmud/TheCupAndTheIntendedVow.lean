import VerifiedTalmud.Catalog
/-! 2:3:1. Use the ordinary undertaking and the intention inferred in the reported incident. The Boolean selects one of these cases. No general claim about every intoxicated person is needed. Yirmeya reports Zeira’s objection to imposing an offering by nazirite language. Keep the inferred intention and the enforceable effect separate. -/
namespace Talmud.TheCupAndTheIntendedVow
open Catalog

def words : List String := ["משנה:", "מָזְגוּ", "לוֹ", "אֶת", "הַכּוֹס", "אָמַר", "הֲרֵינִי", "נָזִיר", "מִמֶּנּוּ", "הֲרֵי", "זֶה", "נָזִיר.", "מַעֲשֶׂה", "בְאִשָּׁה", "אַחַת", "שֶׁהָיְתָה", "שִׁכּוֹרָה.", "מָזְגוּ", "לָהּ", "אֶת", "הַכּוֹס", "וְאָמְרָה", "הֲרֵינִי", "נְזִירָה", "מִמֶּנּוּ", "אָמְרוּ", "חֲכָמִים", "לֹא", "נִתְכַוְונָה", "אֶלָּא", "כְלוֹמַר", "הֲרֵי", "הוּא", "עָלַי", "קָרְבָּן."]
def context2s3p2 : List String := ["הלכה:", "מָזְגוּ", "לוֹ", "אֶת", "הַכּוֹס", "כול׳.", "מַתְנִיתָא", "בְּשֶׁאֵינוֹ", "יָכוֹל.", "אֲבָל", "אִם", "יָכוֹל", "הָדָא", "דְתַנִּינָן.", "מַעֲשֶׂה", "בְאִשָּׁה", "אַחַת", "שֶׁהָיְתָה", "שִׁכּוֹרֶת.", "מָזְגוּ", "לָהּ", "אֶת", "הַכּוֹס.", "אָמְרָה.", "הֲרֵינִי", "נְזִירָה", "מִמֶּנּוּ.", "וְאָמְרוּ", "חֲכָמִים.", "לֹא", "נִתְכַוְונָה", "זוֹ", "אֶלָּא", "כְלוֹמַר.", "הֲרֵי", "הוּא", "עָלַי", "קָרְבָּן.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "זְעִירָה.", "אֲפִילוּ", "לְשׁוֹן", "קָרְבָּן", "אֵינוֹ.", "לָמָּה.", "שֶׁאֵינוֹ", "קוֹבֵעַ", "עָלָיו", "לֹא", "נְזִירוּת", "בִּלְשׁוֹן", "קָרְבָּן", "וְלֹא", "קָרְבָּן", "בִּלְשׁוֹן", "נְזִירוּת."]


inductive Effect where
  | nazir | cupOnly | neither
  deriving DecidableEq
def understood (drunk : Bool) : Effect := if drunk then .cupOnly else .nazir
def enforce (exactLanguage drunk : Bool) : Effect :=
  if exactLanguage && drunk then .neither else understood drunk

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context2s3p2.drop 38).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rav-zera» then decide ((context2s3p2.drop 40).take 3 = ["בְשֵׁם", "רִבִּי", "זְעִירָה."]) else
  false

theorem narrowerIntent (d : Bool) :
    ((words.drop 5).take 7 = ["אָמַר", "הֲרֵינִי", "נָזִיר", "מִמֶּנּוּ", "הֲרֵי", "זֶה", "נָזִיר."] ∧
     (words.drop 27).take 8 = ["לֹא", "נִתְכַוְונָה", "אֶלָּא", "כְלוֹמַר", "הֲרֵי", "הוּא", "עָלַי", "קָרְבָּן."]) ∧
    ((understood d = .cupOnly ↔ d = true) ∧ understood d ≠ .neither) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem languageMismatch (e d : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (context2s3p2.drop 43).take 4 = ["אֲפִילוּ", "לְשׁוֹן", "קָרְבָּן", "אֵינוֹ."] ∧
     (words.drop 21).take 4 = ["וְאָמְרָה", "הֲרֵינִי", "נְזִירָה", "מִמֶּנּוּ"] ∧
     (words.drop 31).take 4 = ["הֲרֵי", "הוּא", "עָלַי", "קָרְבָּן."]) ∧
    ((enforce true d ≠ understood d ↔ d = true) ∧ (enforce e d = .neither ↔ e = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

end Talmud.TheCupAndTheIntendedVow
