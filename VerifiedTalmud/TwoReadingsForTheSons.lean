import VerifiedTalmud.Catalog
/-! 13:3:5. Admon objects to the small-estate rule in the opening Mishnah and Rabban Simeon ben Gamliel agrees with him. The variants here are anonymous. The tree illustrates the reading about support. The begging reading cites wandering children. The two scriptural images distinguish the readings without settling Admon’s objection. -/
namespace Talmud.TwoReadingsForTheSons
open Catalog

def words : List String := ["וְהַבָּנִים", "יִשְׁאֲלוּ", "עַל", "הַפְּתָחִים.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "יִשְׁעֲנוּ.", "מָאן", "דְּאָמַר", "יִשְׁעֲנוּ.", "וְהִשָּׁעֲנוּ", "עַל", "הָעֵץ.", "מָאן", "דְּאָמַר.", "יִשְׁאֲלוּ", "עַל", "הַפְּתָחִים.", "וְנוֹעַ", "יָנוּעוּ", "בָנָיו", "וְשִׁאֵלוּ", "וְדָרְשׁוּ", "מֵחָרְבוֹתֵיהֶם."]

def context13s3p1 : List String := ["משנה:", "אַדְמוֹן", "אָמַר", "שִׁבְעָה.", "מִי", "שֶׁמֵּת", "וְהִנִּיחַ", "בָּנִים", "וּבָנוֹת", "בִּזְמַן", "שֶׁהַנְּכָסִים", "מְרוּבִּין", "הַבָּנִים", "יוֹרְשִׁים", "וְהַבָּנוֹת", "יִזּוֹנוּ.", "נְכָסִים", "מוּעָטִים", "הַבָּנוֹת", "יִזּוֹנוֹת", "וְהַבָּנִים", "יִשְׁאֲלוּ", "עַל", "הַפְּתָחִים.", "אַדְמוֹן", "אוֹמֵר.", "בִּשְׁבִיל", "שֶׁאֲנִי", "זָכָר", "הִפְסַדְתִּי.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "רוֹאֶה", "אֲנִי", "אֶת", "דִּבְרֵי", "אַדְמוֹן."]
inductive Image1789 where | tree | wandering deriving DecidableEq
abbrev image1789 (beg : Bool) : Image1789 := if beg then .wandering else .tree
def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((context13s3p1.drop 24).take 1 = ["אַדְמוֹן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context13s3p1.drop 31).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «admon» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 4 = ["וְהַבָּנִים", "יִשְׁאֲלוּ", "עַל", "הַפְּתָחִים."] ∧
     (words.drop 4).take 4 = ["אִית", "תַּנָּיֵי", "תַנֵּי.", "יִשְׁעֲנוּ."] ∧
     (words.drop 8).take 6 = ["מָאן", "דְּאָמַר", "יִשְׁעֲנוּ.", "וְהִשָּׁעֲנוּ", "עַל", "הָעֵץ."]) ∧
    (image1789 b = .tree ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «admon» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 11 = ["מָאן", "דְּאָמַר.", "יִשְׁאֲלוּ", "עַל", "הַפְּתָחִים.", "וְנוֹעַ", "יָנוּעוּ", "בָנָיו", "וְשִׁאֵלוּ", "וְדָרְשׁוּ", "מֵחָרְבוֹתֵיהֶם."]) ∧
    (image1789 a = image1789 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoReadingsForTheSons
