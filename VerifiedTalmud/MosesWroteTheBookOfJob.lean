import VerifiedTalmud.Catalog
/-! 5:6:4–5. Five books of the Torah, the portion of Balaq and Balaam, and the book of Job. Rebbi Taḥlifa of Caesarea said Job was conciliatory; Rebbi Ze‘ira answered that anyone who is not conciliatory is unfit. The first flag says he was conciliatory; the second that he waived even a curse against him. -/
namespace Talmud.MosesWroteTheBookOfJob
open Catalog

def paragraph4 : List String := ["מֹשֶׁה", "כָתַב", "חֲמִשָּׁה", "סִיפְרֵי", "תוֹרָה.", "וְחָזַר", "וְכָתַב", "פָּרָשַׁת", "בָּלָק", "וּבִלְעַם.", "וְכָתַב", "סִפְרוֹ", "שֶׁל", "אִיּוֹב."]
def paragraph5 : List String := ["אִישׁ", "תָּם", "וְיָשָׁר", "וִירֵא", "אֱלֹהִים", "וְסָר", "מֵרָע.", "אָמַר", "רִבִּי", "תַחְלִיפָא", "קַיְסָרִיָּא.", "שֶׁהָיָה", "וַותְּרָן.", "אָמַר", "לֵיהּ", "רִבִּי", "זְעִירָא.", "וּמָאן", "דְּלֵית", "הוּא", "וַותְּרָן", "לֵית", "הוּא", "כָשֵׁר.", "אֶלָּא", "שֶׁהָיָה", "מְוַותֵּר", "עַל", "קִלְלָתוֹ."]

def words : List String := paragraph4 ++ paragraph5
abbrev booksByMoses (torah balaqPortion job : Nat) : Nat := torah + balaqPortion + job
abbrev distinctive (conciliatory forgivesCurses : Bool) := conciliatory && forgivesCurses

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 0).take 3 = ["מֹשֶׁה", "כָתַב", "חֲמִשָּׁה"]) else
  if p = «balaq» then decide ((words.drop 7).take 2 = ["פָּרָשַׁת", "בָּלָק"]) else
  if p = «balaam» then decide ((words.drop 9).take 1 = ["וּבִלְעַם."]) else
  if p = «job-of-uz» then decide ((words.drop 11).take 3 = ["סִפְרוֹ", "שֶׁל", "אִיּוֹב."]) else
  if p = «rebbi-tahlifa-from-caesarea» then decide ((words.drop 22).take 3 = ["רִבִּי", "תַחְלִיפָא", "קַיְסָרִיָּא."]) else
  if p = «rav-zera» then decide ((words.drop 29).take 2 = ["רִבִּי", "זְעִירָא."]) else
  false

theorem textualCase (t b j : Nat) :
    (inPassage «moses» = true ∧
     inPassage «balaq» = true ∧
     inPassage «balaam» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «rebbi-tahlifa-from-caesarea» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 5 = ["מֹשֶׁה", "כָתַב", "חֲמִשָּׁה", "סִיפְרֵי", "תוֹרָה."]) ∧
    (t = 5 → b = 1 → j = 1 → booksByMoses t b j = 7) := by
  refine ⟨by decide, ?_⟩
  unfold booksByMoses
  omega

theorem consequence (f : Bool) :
    (inPassage «moses» = true ∧
     inPassage «balaq» = true ∧
     inPassage «balaam» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «rebbi-tahlifa-from-caesarea» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 38).take 5 = ["אֶלָּא", "שֶׁהָיָה", "מְוַותֵּר", "עַל", "קִלְלָתוֹ."]) ∧
    (distinctive true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MosesWroteTheBookOfJob
