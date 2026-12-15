import VerifiedTalmud.Catalog
/-! 8:8:2–3. First flag: the blessing is short; second: it is tied to the cup of Grace. A short blessing might be forgotten before drinking; here the Grace is said over the cup, so it is not forgotten. JT רבי בא is taken as rabbi-abba. First flag: he heard the blessing; second: he ate an olive’s bulk with them. One who did not eat with them may answer Amen without hearing. -/
namespace Talmud.BlessTheWineBeforeGrace
open Catalog

def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "בָּא", "עַל", "יְדֵי", "שֶׁהִיא", "בְּרָכָה", "קְטַנָּה", "שֶׁמָּא", "יִשְׁכַּח", "וְיִשְׁתֶּה.", "בְּרַם", "הָכָא", "[מִכֵּיוָן", "שֶׁהוּא", "מְשַׁלְשְׁלָהּ]", "עַל", "הַכּוֹס", "אֵינוֹ", "שׁוֹכֵחַ."]
def paragraph3 : List String := ["הָא", "אַחַר", "יִשְׂרָאֵל", "עוֹנִין", "אָמֵן", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "שָׁמַע.", "לֹא", "כֵן", "תַּנִּי", "שָׁמַע", "וְלֹא", "עָנָה", "יָצָא.", "עָנָה", "וְלֹא", "שָׁמַע", "לֹא", "יָצָא.", "חִיָיה", "בְּרֵיהּ", "דְּרַב", "אָמַר", "בִּשֶׁלֹּא", "אָכַל", "עִמָּהֶן", "כְּזַיִת."]

def words : List String := paragraph2 ++ paragraph3
abbrev mayForget (shortBlessing tiedToCup : Bool) : Bool := shortBlessing && !tiedToCup
abbrev answerAmen (heard ateWithThem : Bool) : Bool := heard || !ateWithThem

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 43).take 3 = ["חִיָיה", "בְּרֵיהּ", "דְּרַב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 4).take 7 = ["עַל", "יְדֵי", "שֶׁהִיא", "בְּרָכָה", "קְטַנָּה", "שֶׁמָּא", "יִשְׁכַּח"]) ∧
    (mayForget true false = true ∧ mayForget true true = false ∧ mayForget false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 43).take 7 = ["חִיָיה", "בְּרֵיהּ", "דְּרַב", "אָמַר", "בִּשֶׁלֹּא", "אָכַל", "עִמָּהֶן"]) ∧
    (answerAmen false false = true ∧ answerAmen false true = false ∧ answerAmen true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BlessTheWineBeforeGrace
