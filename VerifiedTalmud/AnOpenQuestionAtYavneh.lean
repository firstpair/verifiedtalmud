import VerifiedTalmud.Catalog
/-! 3:4:2. The report distinguishes a fact sufficient to resolve the status of all the women from a second circumstance that leaves a question. Under the reported priority, the open question survives only without the first ground. The contrast in the report attributed to Rav Ḥiyya bar Ashi prevents counting the unresolved case as a second sufficient ground for the same collective ruling. -/
namespace Talmud.AnOpenQuestionAtYavneh
open Catalog

def words : List String := ["הלכה:", "שְׁלֹשָׁה", "דְבָרִים", "אָמַר", "רִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה", "לִפְנֵי", "חֲכָמִים", "בַּכֶּרֶם", "בְּיַבְנֶה.", "עַל", "עִיר", "שֶׁהִקִּיפוּהָ", "כַּרְקוֹם.", "אֵי", "זֵהוּ", "כַרָקוֹם.", "רִבִּי", "בָּא", "בְשֵׁם", "רַב", "חִיָיה", "בַּר", "אַשִּׁי.", "כְּגוֹן", "זוֹגִין", "וְשַׁלְשֶׁלָיוֹת", "וּכְלָבִים", "וַאֲוָוזִין", "וְתַרְנוּגַלִּים", "וְאִיסְטְרָטִיּוֹת", "הַמַּקִּיפִין", "אֶת", "הָעִיר.", "וְאָמַר", "רִבִּי", "בָּא", "בְשֵׁם", "רַב", "חִיָיה", "בַּר", "אַשִּׁי.", "מַעֲשֶׂה", "הָיָה", "וּבָרְחָה", "מִשָּׁם", "סוּמָא", "אַחַת.", "הָיְתָה", "שָׁם", "פִּירְצָה", "אַחַת", "מַצֶּלֶת", "אֶת", "הַכֹּל.", "הָיָה", "שָׁם", "מַחְבּוּיָיה", "צְרִיכָה.", "רִבִּי", "זְעִירָא", "רַבָּא", "בַּר", "זַבְדָּא", "רִבִּי", "יִצְחָק", "בַּר", "חֲקוּלַאי", "בְשֵׁם", "רִבִּי", "יוּדָן", "נְשִׂיָיא.", "וּבִלְבַד", "כַּרָקוֹם", "שֶׁלְּאוֹתָהּ", "מַלְכוּת.", "אֲבָל", "כַּרָקוֹם", "שֶׁלְּמַלְכוּת", "אֲחֶרֶת", "כְּלֵיסְטֵים", "הֵן."]

inductive Finding where | openCase | resolved | undecided deriving DecidableEq
def assess (exceptionCase question : Bool) : Finding :=
  if exceptionCase then .resolved else if question then .undecided else .openCase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 4).take 4 = ["רִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 22).take 4 = ["רַב", "חִיָיה", "בַּר", "אַשִּׁי."]) else
  false

theorem textualCase (e q : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 50).take 7 = ["הָיְתָה", "שָׁם", "פִּירְצָה", "אַחַת", "מַצֶּלֶת", "אֶת", "הַכֹּל."] ∧
     (words.drop 57).take 4 = ["הָיָה", "שָׁם", "מַחְבּוּיָיה", "צְרִיכָה."]) ∧
    (assess e q = .undecided ↔ e = false ∧ q = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases q <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 50).take 7 = ["הָיְתָה", "שָׁם", "פִּירְצָה", "אַחַת", "מַצֶּלֶת", "אֶת", "הַכֹּל."] ∧
     (words.drop 57).take 4 = ["הָיָה", "שָׁם", "מַחְבּוּיָיה", "צְרִיכָה."]) ∧
    (assess e true = .resolved ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AnOpenQuestionAtYavneh
