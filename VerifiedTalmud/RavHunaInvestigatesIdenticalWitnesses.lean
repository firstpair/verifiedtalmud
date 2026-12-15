import VerifiedTalmud.Catalog
/-! 4:1:3–4. The flags mark testimony that is exactly the same and testimony that agrees only in essence. Word-for-word agreement made him investigate. The flags mark one witness offering a defense and his colleague supporting him. Rebbi Yose asks whether that is support at all. He is the Amora Rebbi Yose, taken as Rebbi Yose bar Zevida. -/
namespace Talmud.RavHunaInvestigatesIdenticalWitnesses
open Catalog

def paragraph3 : List String := ["רַב", "הוּנָא", "כַּד", "הֲוָה", "חֲמִי", "שַׂהֲדִין", "מְכַוְונָה", "הֲוָה", "חֲקַר", "וְכַד", "הֲוָה", "חֲמִי", "הָכֵין", "וְהָכֵין", "הֲוָה", "מְכַוֵון."]
def paragraph4 : List String := ["כֵּיצַד", "פּוֹתְחִין", "לִזְכוּת.", "אוֹמְרִין.", "אֶיפְשַׁר", "שֶׁזֶּה", "הָרַג", "אֶת", "הַנֶּפֶשׁ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "אִין", "כֵּינִי.", "אָמַר", "אֶחָד", "מִן", "הָעֵדִים.", "יֵשׁ", "לִי", "לְלַמֵּד", "עָלָיו", "זְכוּת.", "וּבָא", "חֲבֵירוֹ", "וְסִיְיעוֹ.", "וְיֵשׁ", "כָּאן", "סִיּוּעַ.", "אִם", "אוֹמֵר", "אַתְּ", "כֵּן", "לֹא", "נִמְצֵאתָ", "חָב", "לַדַּיָינִים.", "וְיֵשׁ", "עֵדִים", "לִשְׁקָרִן."]

def words : List String := paragraph3 ++ paragraph4
abbrev investigates (exactlySame : Bool) (agreeInEssence : Bool) : Bool := exactlySame && !agreeInEssence
abbrev realSupport (oneOffersDefense colleagueSupports : Bool) : Bool := !(oneOffersDefense && colleagueSupports)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 1 = ["הוּנָא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 27).take 1 = ["יוֹסֵי."]) else
  false

theorem textualCase (e a : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 0).take 9 = ["רַב", "הוּנָא", "כַּד", "הֲוָה", "חֲמִי", "שַׂהֲדִין", "מְכַוְונָה", "הֲוָה", "חֲקַר"]) ∧
    (investigates e a = true ↔ e = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem consequence (o c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 39).take 6 = ["וּבָא", "חֲבֵירוֹ", "וְסִיְיעוֹ.", "וְיֵשׁ", "כָּאן", "סִיּוּעַ."]) ∧
    (realSupport o c = false ↔ o = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

end Talmud.RavHunaInvestigatesIdenticalWitnesses
