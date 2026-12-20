import VerifiedTalmud.Catalog
import VerifiedTalmud.LastDeposits
/-! 9:7:1. Pair the payment with an indicator of the guilt offering specified in the admission clause. With witnesses, the theft case adds exactly one principal over the loss case. Compare money separately from the guilt offering. The same confession rule applies to the two initial accounts. Assume the increment is positive and smaller than the deposit. Keep restitution to relatives separate from a dying depositor’s direction. Zebida reports Abba bar Mamal’s witness condition. Even assuming the ownership claim in the case of Abba bar Ḥana’s wife is credible as Rav suggests, the formal witness condition remains independent. -/
namespace Talmud.DepositsAndVoluntaryAdmission
open Catalog

def words : List String := ["משנה:", "אֵיכָן", "פִּקְדוֹנִי.", "אָמַר", "לוֹ", "אָבַד", "מַשְׁבִּיעֲךָ", "אֲנִי", "וְאָמַר", "אָמֵן", "וְהָעֵידִים", "מֵעִידִין", "אוֹתוֹ", "שֶׁאֲכָלוֹ", "מְשַׁלֵּם", "אֶת", "הַקֶּרֶן.", "הוֹדָה", "מֵעַצְמוֹ", "מְשַׁלֵּם", "קֶרֶן", "וְחוֹמֶשׁ", "וְאָשָׁם.", "אֵיכָן", "פִּקְדוֹנִי.", "אָמַר", "לוֹ", "נִגְנַב", "מַשְׁבִּיעֲךָ", "אֲנִי", "וְאָמַר", "אָמֵן", "וְהָעֵידִים", "מֵעִידִין", "אוֹתוֹ", "שֶׁגְּנָבוֹ", "מְשַׁלֵּם", "תַּשְׁלוּמֵי", "כֶפֶל.", "הוֹדָה", "מֵעַצְמוֹ", "מְשַׁלֵּם", "קֶרֶן", "וְחוֹמֶשׁ", "וְאָשָׁם.", "הַגּוֹזֵל", "אֶת", "אָבִיו", "וְנִשְׁבַּע", "לוֹ", "וָמֵת", "הֲרֵי", "זֶה", "מְשַׁלֵּם", "קֶרֶן", "וְחוֹמֶשׁ", "לְבָנָיו", "אוֹ", "לְאֶחָיו", "וְאִם", "אֵינוֹ", "רוֹצֶה", "אוֹ", "שֶׁאֵין", "לוֹ", "לוֹוֶה", "וּבַעֲלֵי", "הַחוֹב", "בָּאִין", "וְנִפְרָעִין."]
def context9s7p2 : List String := ["הלכה:", "אֵיכָן", "פִּקְדוֹנִי.", "וְאָמַר", "לוֹ", "אָבַד", "כול׳.", "תַּנֵּי.", "אֵין", "מְקַבְּלִין", "פִּיקָּדוֹן", "מִנָּשִׁים", "וַעֲבָדִים", "וּקְטַנִּים.", "קִיבֵּל", "מֵאִשָּׁה", "יַחֲזִיר", "לָהּ.", "מֵתָה", "יַחֲזִיר", "לְבַעֲלָהּ.", "מֵעֶבֶד", "יַחֲזִיר", "לוֹ.", "וְאִם", "מֵת", "יַחֲזִיר", "לְרַבּוֹ.", "מִקָּטָן", "יַחֲזִיר", "לוֹ.", "מֵת", "יַחֲזִיר", "לְאָבִיו.", "וְעוֹשֶה", "בָהֶן", "סְגוּלָּה.", "וְכוּלָּן", "שֶׁאָמְרוּ", "בִשְׁעַת", "מוֹתָן", "יִינָתְנוּ", "לִפְלוֹנִי", "שֶׁהֵן", "שֶׁלּוֹ.", "יַעֲשֶׂה", "פֵירוּשׁ", "לְפֵירוּשׁוֹ.", "רִבִּי", "זְבִידָא", "בְשֵׁם", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "וּבִלְבַד", "בְּעֵדִים.", "כְּהָדָא", "אִיתַת", "דְּרִבִּי", "בָּא", "בַּר", "חָנָה", "מִי", "דָמְכָא", "אָמְרָה.", "אָהֵן", "קִידּוּשָׁא", "דִבְרַתִּי.", "וְהוּא", "אָמַר.", "לֵית", "הוּא", "אֶלָּא", "דִידִי.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רַב", "אָמַר.", "אֵין", "אָדָם", "מָצוּי", "לְשַׁקֵּר", "בִּשְׁעַת", "מִיתָה."]


def remedy (theft admits : Bool) (principal supplement : Nat) : Nat × Bool :=
  if admits then (principal + supplement, true)
  else if theft then (2*principal, false) else (principal, false)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-zevida» then decide ((context9s7p2.drop 48).take 2 = ["רִבִּי", "זְבִידָא"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((context9s7p2.drop 50).take 5 = ["בְשֵׁם", "רִבִּי", "בָּא", "בַּר", "מָמָל."]) else
  if p = «rabbah-b-hanah» then decide ((context9s7p2.drop 59).take 4 = ["דְּרִבִּי", "בָּא", "בַּר", "חָנָה"]) else
  if p = «rav» then decide ((context9s7p2.drop 77).take 2 = ["קוֹמֵי", "רַב"]) else
  false

theorem testimony (p f : Nat) :
    ((words.drop 10).take 7 = ["וְהָעֵידִים", "מֵעִידִין", "אוֹתוֹ", "שֶׁאֲכָלוֹ", "מְשַׁלֵּם", "אֶת", "הַקֶּרֶן."] ∧
     (words.drop 32).take 7 = ["וְהָעֵידִים", "מֵעִידִין", "אוֹתוֹ", "שֶׁגְּנָבוֹ", "מְשַׁלֵּם", "תַּשְׁלוּמֵי", "כֶפֶל."]) ∧
    ((remedy true false p f).1 - (remedy false false p f).1 = p) := by
  refine ⟨by decide, ?_⟩
  simp [remedy] <;> omega

theorem admission (p f : Nat) :
    ((words.drop 17).take 6 = ["הוֹדָה", "מֵעַצְמוֹ", "מְשַׁלֵּם", "קֶרֶן", "וְחוֹמֶשׁ", "וְאָשָׁם."] ∧
     (words.drop 39).take 6 = ["הוֹדָה", "מֵעַצְמוֹ", "מְשַׁלֵּם", "קֶרֶן", "וְחוֹמֶשׁ", "וְאָשָׁם."]) ∧
    (0 < f → f < p → remedy false true p f = remedy true true p f ∧ (remedy true true p f).2 = true ∧ p < (remedy true true p f).1 ∧ (remedy true true p f).1 < 2*p) := by
  refine ⟨by decide, ?_⟩
  simp [remedy] <;> omega

theorem deathAndDelivery (w : Prop) :
    (inPassage «rebbi-zevida» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbah-b-hanah» = true ∧
     inPassage «rav» = true ∧
     (context9s7p2.drop 55).take 2 = ["וּבִלְבַד", "בְּעֵדִים."] ∧
     (words.drop 45).take 6 = ["הַגּוֹזֵל", "אֶת", "אָבִיו", "וְנִשְׁבַּע", "לוֹ", "וָמֵת"] ∧
     (words.drop 56).take 3 = ["לְבָנָיו", "אוֹ", "לְאֶחָיו"]) ∧
    (LastDeposits.redirect «rebbi-zevida» True True w ↔ w) := by
  refine ⟨by decide, ?_⟩
  simp [LastDeposits.redirect]

end Talmud.DepositsAndVoluntaryAdmission
