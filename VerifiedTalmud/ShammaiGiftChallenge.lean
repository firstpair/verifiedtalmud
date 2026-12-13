import VerifiedTalmud.Catalog
/-! 5:6:4. In Rabbi Yose’s report, Shammai requires recovery from both the buyers and the sacred fund before a challenge to Jonathan’s gift can proceed. After the sale and dedication, the gift exhausts the balance of the estate. -/
namespace Talmud.ShammaiGiftChallenge
open Catalog

def words : List String := ["וְאָמַר", "רִבִּי", "יוֹחָנָן.", "נִיכָּר", "זֶה", "שֶׁהוּא", "תַּלְמִיד", "חָכָם.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "אָכֵין", "הֲוָה", "עוֹבְדָא.", "יוֹנָתָן", "בַּר", "עוּזִּיאֵל", "הִדִּירוֹ", "אָבִיו", "מִנְּכָסָיו", "וְעָמַד", "וּכְתָבָן", "לְשַׁמַּי.", "מַה", "עָשָׂה", "שַׁמַּי.", "מָכַר", "מִקְצָת", "וְהִקְדִּישׁ", "מִקְצָת", "וְנָתַן", "לוֹ", "מַתָּנָה", "אֶת", "הַשְּׁאָר", "וְאָמַר.", "כָּל", "מִי", "שֶׁיָּבוֹא", "וִיעַרְעֵר", "עַל", "הַמַּתָּנָה", "הַזֹּאת", "יוֹצִיא", "מִיַּד", "הַלְּקוּחוֹת", "וּמִיַּד", "הַהֶקְדֵּשׁ", "וְאַחַר", "כָּךְ", "יוֹצִיא", "מִיַּד", "זֶה."]

def canProceed (buyers sacred : Bool) := buyers && sacred

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan-b-uziel» then decide ((words.drop 16).take 3 = ["יוֹנָתָן", "בַּר", "עוּזִּיאֵל"]) else
  if p = «shammai» then decide ((words.drop 27).take 1 = ["שַׁמַּי."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 9).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rabbi-yonatan-b-uziel» = true ∧
     inPassage «shammai» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 45).take 10 = ["יוֹצִיא", "מִיַּד", "הַלְּקוּחוֹת", "וּמִיַּד", "הַהֶקְדֵּשׁ", "וְאַחַר", "כָּךְ", "יוֹצִיא", "מִיַּד", "זֶה."]) ∧
    (canProceed b s = true ↔ b = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (estate sold sacred : Nat) :
    (inPassage «rabbi-yonatan-b-uziel» = true ∧
     inPassage «shammai» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 28).take 9 = ["מָכַר", "מִקְצָת", "וְהִקְדִּישׁ", "מִקְצָת", "וְנָתַן", "לוֹ", "מַתָּנָה", "אֶת", "הַשְּׁאָר"]) ∧
    (sold + sacred ≤ estate → estate - sold - sacred + sold + sacred = estate) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShammaiGiftChallenge
