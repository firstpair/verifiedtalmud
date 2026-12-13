import VerifiedTalmud.Catalog
/-! 8:1:7. Record payment on breakage and theft for each party. A counterexample to the stated comparison needs a borrower who pays on breakage and escapes payment on theft while the paid custodian has the opposite pattern. Applying the same comparison to captivity would force both conclusions, but only if the paid custodian already paid for captivity. The passage introduces a separate reading for captivity. Here c is the conclusion under that hypothetical extra premise. -/
namespace Talmud.AkivaAndTheBorrowerInference
open Catalog

def words : List String := ["אֵין", "כָּתוּב", "בְּשׁוֹאֵל", "אֶלָּא", "שְׁבוּרָה.", "אֲבֵידָה", "וּגְנֵיבָה", "מְנַיִין.", "וְדִין", "הוּא.", "מָה", "אִם", "נוֹשֵׂא", "שָׂכָר", "וְהַשּׁוֹכֵר", "שֶׁאֵין", "מְשַׁלְּמִין", "שְׁבוּרָה", "וּמֵתָה", "מְשַׁלְּמִין", "גְּנֵיבָה", "וָאֲבֵידָה.", "שׁוֹאֵל", "שֶׁמְשַׁלֵּם", "שְׁבוּרָה", "וּמֵתָה", "אֵינוֹ", "דִין", "שֶׁיְּשַׁלֵּם", "אֲבֵידָה", "וּגְנֵיבָה.", "וְתַנֵּי", "עֲלָהּ.", "הֲרֵי", "זֶה", "קַל", "וָחוֹמֶר", "שֶׁאֵין", "עָלָיו", "תְּשׁוּבָה.", "שְׁבוּיָיה", "מְנַיִין.", "נֶאֱמַר", "כָּאן", "וְנִשְׁבַּר", "אוֹ", "מֵת", "וְנֶאֱמַר", "לְהַלָּן", "וּמֵת", "אוֹ", "נִשְׁבַּר.", "מַה", "לְהַלָּן", "שְׁבוּיָה", "עִמָּהֶן", "אַף", "כָּאן", "שְׁבוּיָה", "עִמָּהֶן.", "עַד", "כְּדוֹן", "כְּרִבִּי", "עֲקִיבָה.", "כְּרִבִּי", "יִשְׁמָעֵאל.", "רִבִּי", "יִשְׁמָעֵאל", "כְּרִבִּי", "נָתָן.", "רִבִּי", "נָתָן", "אוֹמֵר.", "אוֹ.", "לְרַבּוֹת", "אֶת", "הַשְּׁבוּיָה.", "וּכְרִבִּי", "מֵאִיר", "דְּאָמַר.", "גְּזֵרָה", "שָׁוָה", "בְמָקוֹם", "שֶׁבָּאת.", "מַה", "לְהַלָּן", "נִשְׁבָּעִין", "עַל", "הָאוֹנְסִין.", "אַף", "כָּאן", "נִשְׁבָּעִין", "עַל", "הָאוֹנְסִין.", "עוּד", "דְּרִבִּי", "נָתָן.", "דְּרִבִּי", "נָתָן", "אוֹמֵר.", "אוֹ", "מֵת.", "לְרַבּוֹת", "אֶת", "הַשְּׁבוּיָה."]

def stronger (breakA theftA breakB theftB : Bool) := (breakB && !breakA && theftA) && !theftB

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 62).take 2 = ["כְּרִבִּי", "עֲקִיבָה."]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 64).take 2 = ["כְּרִבִּי", "יִשְׁמָעֵאל."]) else
  if p = «rabbi-meir» then decide ((words.drop 77).take 2 = ["וּכְרִבִּי", "מֵאִיר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 7 = ["נוֹשֵׂא", "שָׂכָר", "וְהַשּׁוֹכֵר", "שֶׁאֵין", "מְשַׁלְּמִין", "שְׁבוּרָה", "וּמֵתָה"] ∧
     (words.drop 19).take 3 = ["מְשַׁלְּמִין", "גְּנֵיבָה", "וָאֲבֵידָה."] ∧
     (words.drop 22).take 4 = ["שׁוֹאֵל", "שֶׁמְשַׁלֵּם", "שְׁבוּרָה", "וּמֵתָה"]) ∧
    (stronger a b true false = true ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (t c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 33).take 7 = ["הֲרֵי", "זֶה", "קַל", "וָחוֹמֶר", "שֶׁאֵין", "עָלָיו", "תְּשׁוּבָה."] ∧
     (words.drop 40).take 2 = ["שְׁבוּיָיה", "מְנַיִין."] ∧
     (words.drop 56).take 4 = ["אַף", "כָּאן", "שְׁבוּיָה", "עִמָּהֶן."]) ∧
    (((¬ (stronger false true true t = true)) ∧ (¬ (stronger false true true c = true))) ↔ t = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

end Talmud.AkivaAndTheBorrowerInference
