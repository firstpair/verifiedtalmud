import VerifiedTalmud.Catalog
/-! 6:5:2–4. Rebbi Lazar (rabbi-elazar-b-pedat, “Lazar” in the Jerusalem Talmud) reads “a sheaf”: one you can stretch out your hand and take (1), not a stack (0). Rebbi Jonah: a sheaf of two seah that was forgotten is not a forgotten sheaf; Rebbi Yose adds a condition about the ears. Rebbi Yose is taken as rabbi-yose-b-zevida by the project convention for the Amora Rebbi Yose of the Jerusalem Talmud. -/
namespace Talmud.ForgottenSheafOfTwoSeah
open Catalog

def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "לָעְזָר", "כְּתִיב", "כִּי", "תִקְצוֹר", "קְצִירְךָ", "בְשָׂדֶךְ", "וְשָׁכַחְתָּ", "עוֹמֶר", "בַּשָּׂדֶה.", "עוֹמֶר", "שֶׁאַתְּ", "יָכוֹל", "לִפְשׁוֹט", "יָדְךָ", "וְלִיטְלוֹ.", "אִית", "תַּנָּיֵי", "תַּנֵּי", "וְשָׁכַחְתָּ", "עוֹמֶר", "וְלֹא", "גָדִישׁ."]
def paragraph3 : List String := ["הֵיךְ", "עֲבִידָא", "שָׁכַח", "עוֹמֶר", "אֶחָד", "בְּצִידּוֹ", "אִין", "תַּעֲבִדִּינָהּ", "עוֹמֶר", "דִּבְרֵי", "הַכֹּל", "שִׁכְחָה.", "וְאִין", "תַּעֲבִדִּינָהּ", "גָּדִישׁ", "מַחְלוֹקֶת", "שַׁמַּאי", "וְהִלֵּל.", "שָׁכַח", "שְׁנֵי", "עוֹמָרִין", "בְּצִדּוֹ", "אִין", "תַּעֲבִדִּינָהּ", "עוֹמֶר", "מַחְלוֹקֶת", "בֵּית", "שַׁמַּאי", "וְהִלֵּל", "אִין", "תַּעֲבְדִּינֵיהּ", "גָּדִישׁ", "אֵינוֹ", "נִידּוֹן", "כְּשׁוּרָה."]
def paragraph4 : List String := ["אָמַר", "רִבִּי", "יוֹנָה", "כִּי", "תִקְצוֹר", "קְצִירְךָ", "בְשָׂדֶךְ", "וְשָׁכַחְתָּ", "עוֹמֶר", "בַּשָּׂדֶה.", "עוֹמֶר", "שֶׁיֵּשׁ", "בּוֹ", "סְאָתַיִם", "וּשְׁכָחוֹ", "אֵינוֹ", "שִׁכְחָה.", "קָמָה", "שֶׁיֵּשׁ", "בָּהּ", "סְאָתַיִם", "וּשְׁכָחָהּ", "אֵינָהּ", "שִׁכְחָה.", "אָמַר", "רִבִּי", "יוֹסֵי", "וּבִלְבַד", "שִׁבֳּלִין.", "הָיוּ", "דַקּוֹת", "רוֹאִין", "אוֹתָן", "כְּאִילּוּ", "הֵן", "אֲרוּכוֹת.", "שְׁדוּפוֹת", "רוֹאִין", "אוֹתָן", "כְּאִילּוּ", "הֵן", "מְלֵיאוֹת."]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev forgottenSheaf (reachable seah : Nat) : Bool := decide (reachable = 1 ∧ seah < 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 3 = ["אָמַר", "רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-yonah» then decide ((words.drop 60).take 3 = ["אָמַר", "רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 84).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 12).take 6 = ["עוֹמֶר", "שֶׁאַתְּ", "יָכוֹל", "לִפְשׁוֹט", "יָדְךָ", "וְלִיטְלוֹ."]) ∧
    (forgottenSheaf 1 1 = true ∧ forgottenSheaf 0 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 70).take 7 = ["עוֹמֶר", "שֶׁיֵּשׁ", "בּוֹ", "סְאָתַיִם", "וּשְׁכָחוֹ", "אֵינוֹ", "שִׁכְחָה."]) ∧
    (2 ≤ s → forgottenSheaf 1 s = false) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp only [forgottenSheaf, decide_eq_false_iff_not]
  omega

end Talmud.ForgottenSheafOfTwoSeah
