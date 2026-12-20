import VerifiedTalmud.Catalog
/-! 9:11:1, 9:11:2, 9:11:3, 9:11:5. Hold the disputed balance unpaid for purposes of the test. The next-day payment dispute between Reish Lakish and Yose ben Ḥanina concerns that premise. Witnesses here attest the timely demand. Start from personal hire and test the additional animal and implement categories separately. The interpretation of land also mentions enslaved labor. Assume nonpayment. Track the original hirer and the named payor in that order. Exactly one is exposed after demand, with neither exposed by this rule without demand. Keep the same-day command and the separate overnight prohibition as two flags under the interpretation quoted here. -/
namespace Talmud.WagesClaimAndAssignment
open Catalog

def paragraph1 : List String := ["משנה:", "אֶחָד", "שְׂכַר", "הָאָדָם", "וְאֶחָד", "שְׂכַר", "הַבְּהֵמָה", "וְאֶחָד", "שְׂכַר", "הַכֵּלִים", "יֵשׁ", "בּוֹ", "מִשּׁוּם", "בְּיוֹמוֹ", "תִּתֵּן", "שְׂכָרוֹ", "וְיֵשׁ", "בּוֹ", "מִשּׁוּם", "לֹא", "תָלִין", "פְּעוּלַּת", "שָׂכִיר", "עַד", "בּוֹקֶר.", "אֵימָתַי", "בִּזְמַן", "שֶׁתְּבָעוֹ.", "לֹא", "תְבָעוֹ", "אֵינוֹ", "עוֹבֵר", "עָלָיו.", "הִמְחָהוּ", "אֵצֶל", "חֶנְוָונִי", "אוֹ", "אֵצֶל", "שׁוּלְחָנִי", "אֵינוֹ", "עוֹבֵר", "עָלָיו.", "הַשָּׂכִיר", "נִשְׁבַּע", "בִּזְמַנּוֹ", "וְנוֹטֵל", "עָבַר", "זְמַנּוֹ", "אֵינוֹ", "נִשְׁבַּע", "וְנוֹטֵל.", "וְאִם", "יֵשׁ", "עֵדִים", "שֶׁתְּבָעוֹ", "הֲרֵי", "זֶה", "נִשְׁבַּע", "וְנוֹטֵל.", "גֵּר", "תּוֹשָׁב", "יֵשׁ", "בּוֹ", "מִשּׁוּם", "בְּיוֹמוֹ", "תִּתֵּן", "שְׂכָרוֹ", "וְאֵין", "בּוֹ", "מִפְּנֵי", "לֹא", "תָלִין", "פְּעוּלַּת", "שָׂכִיר", "אִתְּךָ", "עַד", "בּוֹקֶר."]
def paragraph2 : List String := ["הלכה:", "אֶחָד", "שְׂכַר", "הָאָדָם", "כול׳.", "כְּתִיב", "לֹא", "תַעֲשׁוֹק", "עָנִי", "וְאֶבְיוֹן", "מֵאֲחֶיךָ.", "אֵילּוּ", "יִשְׂרָאֵל.", "מִגֵּרְךָ.", "זֶה", "גֵר", "צֶדֶק.", "בְּאַרְצְךָ.", "לְרַבּוֹת", "הַבְּהֵמָה", "וְהָעֲבָדִים.", "בִּשְׁעָרֶיךָ.", "לְרַבּוֹת", "הַמִּטַּלְטְלִין."]
def paragraph3 : List String := ["תַּנֵּי.", "יָכוֹל", "הִמְחָהוּ", "אֵצֶל", "חֶנְוָונִי", "אוֹ", "אֵצֶל", "שׁוּלְחָנִי", "יְהֵא", "עוֹבֵר", "עָלָיו.", "אֵינוֹ", "עוֹבֵר", "עָלָיו", "אֲבָל", "עוֹבְרִין", "הֵן", "עָלָיו.", "אֵימָתַי.", "בִּזְמַן", "שֶׁתְּבָעוֹ.", "לֹא", "תְבָעוֹ", "אֵינוֹ", "עוֹבֵר", "עָלָיו."]
def paragraph5 : List String := ["גֵּר", "תּוֹשָׁב", "יֵשׁ", "בּוֹ", "מִשּׁוּם", "בְּיוֹמוֹ", "תִּתֵּן", "שְׂכָרוֹ", "כול׳.", "כְּתִיב", "לא", "תַעֲשׁוֹק", "אֶת", "רֵעֲךָ.", "פְּרָט", "לְגֵר", "תּוֹשָׁב."]
def context9s11p4 : List String := ["הַשָּׂכִיר", "בִּזְמַנּוֹ", "נִשְׁבַּע", "וְנוֹטֵל.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "בְּשֶׁאָמַר", "לוֹ.", "נָתַתִּי.", "אֲבָל", "אִם", "אָמַר", "לוֹ.", "אֶתֵּן", "לְמָחָר.", "אִם", "אָמַר", "לוֹ.", "נָתַתִּי.", "אֵינוֹ", "נֶאֱמָן.", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "אוֹמֵר.", "וַאֲפִילוּ", "לְמָחָר", "אִם", "אָמַר", "לוֹ.", "נָתַתִּי.", "נֶאֱמָן."]
def context9s11p1 : List String := ["משנה:", "אֶחָד", "שְׂכַר", "הָאָדָם", "וְאֶחָד", "שְׂכַר", "הַבְּהֵמָה", "וְאֶחָד", "שְׂכַר", "הַכֵּלִים", "יֵשׁ", "בּוֹ", "מִשּׁוּם", "בְּיוֹמוֹ", "תִּתֵּן", "שְׂכָרוֹ", "וְיֵשׁ", "בּוֹ", "מִשּׁוּם", "לֹא", "תָלִין", "פְּעוּלַּת", "שָׂכִיר", "עַד", "בּוֹקֶר.", "אֵימָתַי", "בִּזְמַן", "שֶׁתְּבָעוֹ.", "לֹא", "תְבָעוֹ", "אֵינוֹ", "עוֹבֵר", "עָלָיו.", "הִמְחָהוּ", "אֵצֶל", "חֶנְוָונִי", "אוֹ", "אֵצֶל", "שׁוּלְחָנִי", "אֵינוֹ", "עוֹבֵר", "עָלָיו.", "הַשָּׂכִיר", "נִשְׁבַּע", "בִּזְמַנּוֹ", "וְנוֹטֵל", "עָבַר", "זְמַנּוֹ", "אֵינוֹ", "נִשְׁבַּע", "וְנוֹטֵל.", "וְאִם", "יֵשׁ", "עֵדִים", "שֶׁתְּבָעוֹ", "הֲרֵי", "זֶה", "נִשְׁבַּע", "וְנוֹטֵל.", "גֵּר", "תּוֹשָׁב", "יֵשׁ", "בּוֹ", "מִשּׁוּם", "בְּיוֹמוֹ", "תִּתֵּן", "שְׂכָרוֹ", "וְאֵין", "בּוֹ", "מִפְּנֵי", "לֹא", "תָלִין", "פְּעוּלַּת", "שָׂכִיר", "אִתְּךָ", "עַד", "בּוֹקֶר."]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph5

inductive Hire where
  | person | animal | implement
  deriving DecidableEq
def collect (timely witnesses : Bool) := timely || witnesses
def scope (land gates : Bool) : Hire → Bool
  | .person => true
  | .animal => land
  | .implement => gates
def responsible (demand draft : Bool) := (demand && !draft, demand && draft)
def rules (resident : Bool) := (true, !resident)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context9s11p4.drop 4).take 3 = ["רֵישׁ", "לָקִישׁ", "אָמַר."]) else
  if p = «rabbi-yose-b-chanina» then decide ((context9s11p4.drop 22).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה"]) else
  false

theorem timeOfClaim (t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 42).take 9 = ["הַשָּׂכִיר", "נִשְׁבַּע", "בִּזְמַנּוֹ", "וְנוֹטֵל", "עָבַר", "זְמַנּוֹ", "אֵינוֹ", "נִשְׁבַּע", "וְנוֹטֵל."] ∧
     (words.drop 51).take 8 = ["וְאִם", "יֵשׁ", "עֵדִים", "שֶׁתְּבָעוֹ", "הֲרֵי", "זֶה", "נִשְׁבַּע", "וְנוֹטֵל."]) ∧
    (collect t true ≠ collect t false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem animalsAndMovables (a b : Bool) :
    ((words.drop 94).take 4 = ["בְּאַרְצְךָ.", "לְרַבּוֹת", "הַבְּהֵמָה", "וְהָעֲבָדִים."] ∧
     (words.drop 98).take 3 = ["בִּשְׁעָרֶיךָ.", "לְרַבּוֹת", "הַמִּטַּלְטְלִין."]) ∧
    ((scope a b .person = true ∧ scope a b .animal = true ∧ scope a b .implement = true) ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem draft (d b : Bool) :
    ((words.drop 112).take 7 = ["אֵינוֹ", "עוֹבֵר", "עָלָיו", "אֲבָל", "עוֹבְרִין", "הֵן", "עָלָיו."] ∧
     (words.drop 122).take 5 = ["לֹא", "תְבָעוֹ", "אֵינוֹ", "עוֹבֵר", "עָלָיו."]) ∧
    ((responsible d b).1 ≠ (responsible d b).2 ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

theorem resident (r : Bool) :
    ((context9s11p1.drop 13).take 3 = ["בְּיוֹמוֹ", "תִּתֵּן", "שְׂכָרוֹ"] ∧
     (words.drop 127).take 8 = ["גֵּר", "תּוֹשָׁב", "יֵשׁ", "בּוֹ", "מִשּׁוּם", "בְּיוֹמוֹ", "תִּתֵּן", "שְׂכָרוֹ"] ∧
     (words.drop 141).take 3 = ["פְּרָט", "לְגֵר", "תּוֹשָׁב."]) ∧
    ((rules r).1 ≠ (rules r).2 ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WagesClaimAndAssignment
