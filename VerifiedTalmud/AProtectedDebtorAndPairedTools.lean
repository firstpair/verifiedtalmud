import VerifiedTalmud.Catalog
import VerifiedTalmud.PledgeReturn
/-! 9:13:1, 9:13:3. Keep the debtor-based rule independent of the separate protection of mill implements. For a single proposed pledge with no routine return visits, use the two readings of the widow clause. Use independent seizure flags for the two blades or two cows. Taking only one gives exactly one count and taking both gives two. -/
namespace Talmud.AProtectedDebtorAndPairedTools
open Catalog

def paragraph1 : List String := ["משנה:", "אַלְמָנָה", "בֵּין", "שֶׁהִיא", "עֲנִיָיה", "בֵּין", "שֶׁהִיא", "עֲשִׁירָה", "אֵין", "מְמַשְׁכְּנִין", "אוֹתָהּ", "שֶׁנֶּאֱמַר", "וְלֹא", "תַחֲבוֹל", "בֶּגֶד", "אַלְמָנָה.", "הַחוֹבֵל", "אֶת", "הָרֵיחַיִם", "עוֹבֵר", "בְּלֹא", "תַעֲשֶׂה", "וְחַיָיב", "מְשּׁוּם", "שְׁנֵי", "כֵלִים", "שֶׁנֶּאֱמַר", "לֹא", "יַחֲבוֹל", "רֵיחַיִם", "וָרָכֶב.", "וְלֹא", "רֵיחַיִם", "וָרֶכֶב", "בִּלְבַד", "אָמְרוּ", "אֶלָּא", "כָּל", "דָּבָר", "שֶׁעוֹשִׂין", "בּוֹ", "אוֹכֶל", "נֶפֶשׁ", "שֶׁנֶּאֱמַר", "כִּי", "נֶפֶשׁ", "הוּא", "חוֹבֵל."]
def paragraph3 : List String := ["הַחוֹבֵל", "זוּג", "שֶׁלַּסַּפָּרִין", "עוֹבֵר", "עַל", "זֶה", "בִּפְנֵי", "עַצְמוֹ", "וְעַל", "זֶה", "בִּפְנֵי", "עַצְמוֹ.", "חָבַל", "אֶחָד", "מֵהֶן", "אֵינוֹ", "עוֹבֵר", "[אֶלָּא]", "עַל", "אֶחָד", "מֵהֶן.", "הַמְמַשְׁכֵּן", "צֶמֶד", "פָּרוֹת", "עוֹבֵר", "עַל", "זֶה", "בִּפְנֵי", "עַצְמוֹ", "וְעַל", "זֶה", "בִּפְנֵי", "עַצְמוֹ.", "מִישְׁכֵּן", "אֶחָד", "מֵהֶם", "אֵינוֹ", "עוֹבֵר", "אֶלָּא", "עַל", "אֶחָד", "מֵהֶן", "בִּלְבַד."]
def context9s13p2 : List String := ["הלכה:", "אַלְמָנָה", "בֵּין", "שֶׁהִיא", "עֲנִיָיה", "בֵּין", "שֶׁהִיא", "עֲשִׁירָה", "אֵין", "מְמַשְׁכְּנִין", "אוֹתָהּ", "כול׳.", "תַּנֵּי.", "אַלְמָנָה", "בֵּין", "עֲנִיָיה", "בֵּין", "עֲשִׁירָה", "אֵין", "מְמַשְׁכְּנִין", "אוֹתָהּ.", "שֶׁנֶּאֱמַר", "לֹא", "תַּחֲבֹל", "בֶּגֶד", "אַלְמָנָה.", "אֶחָד", "עֲנִיָיה", "וְאֶחָד", "עֲשִׁירָה.", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "עֲנִיָיה", "אֵין", "מְמַשְׁכְּנִין", "אוֹתָהּ", "כָּל", "עִיקָּר.", "עֲשִׁירָה", "מְמַשְׁכְּנִין", "אוֹתָהּ", "וְאֵינוֹ", "מַחֲזִיר.", "שֶׁמִּתּוֹךְ", "שֶׁבָּא", "אֶצְלָהּ", "מַשִּׂיאָהּ", "שֵׁם", "רַע."]
def words : List String := paragraph1 ++ paragraph3

def counts (first second : Bool) := (if first then 1 else 0) + (if second then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context9s13p2.drop 30).take 3 = ["דִּבְרֵי", "רִבִּי", "מֵאִיר."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context9s13p2.drop 33).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר."]) else
  false

theorem widow (poor : Prop) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 10 = ["אַלְמָנָה", "בֵּין", "שֶׁהִיא", "עֲנִיָיה", "בֵּין", "שֶׁהִיא", "עֲשִׁירָה", "אֵין", "מְמַשְׁכְּנִין", "אוֹתָהּ"] ∧
     (words.drop 16).take 10 = ["הַחוֹבֵל", "אֶת", "הָרֵיחַיִם", "עוֹבֵר", "בְּלֹא", "תַעֲשֶׂה", "וְחַיָיב", "מְשּׁוּם", "שְׁנֵי", "כֵלִים"]) ∧
    ((PledgeReturn.permits «rabbi-yehudah-b-ilai» (fun _ => poor) (fun _ => True) (fun _ => False) ∧ ¬ PledgeReturn.permits «rabbi-meir» (fun _ => poor) (fun _ => True) (fun _ => False)) ↔ ¬ poor) := by
  refine ⟨by decide, ?_⟩
  rw [PledgeReturn.divergence]
  simp

theorem separateComponents (a b : Bool) :
    ((words.drop 48).take 12 = ["הַחוֹבֵל", "זוּג", "שֶׁלַּסַּפָּרִין", "עוֹבֵר", "עַל", "זֶה", "בִּפְנֵי", "עַצְמוֹ", "וְעַל", "זֶה", "בִּפְנֵי", "עַצְמוֹ."] ∧
     (words.drop 69).take 12 = ["הַמְמַשְׁכֵּן", "צֶמֶד", "פָּרוֹת", "עוֹבֵר", "עַל", "זֶה", "בִּפְנֵי", "עַצְמוֹ", "וְעַל", "זֶה", "בִּפְנֵי", "עַצְמוֹ."]) ∧
    ((counts a b = 1 ↔ a ≠ b) ∧ (counts a b = 2 ↔ a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AProtectedDebtorAndPairedTools
