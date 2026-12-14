import VerifiedTalmud.Catalog
/-! 4:1:9–10. Rabban Gamliel did not tell them it was permitted; he rose and left. He is taken as Rabban Gamliel of Yavne. They entered one after the other. Yehuda and Hillel are taken as Rabbi Yehuda Nesia the first and his brother, sons of the later Rabban Gamliel, son of Rabbi. -/
namespace Talmud.LocalCustomAndTheBench
open Catalog

def paragraph9 : List String := ["יוֹשְׁבִין", "עַל", "סַפְסֵלוֹ", "שֶׁלְגּוֹי", "בַשַּׁבָּת.", "מַעֲשֶׂה", "בְרַבָּן", "גַּמְלִיאֵל", "שֶׁיָּשַׁב", "לוֹ", "עַל", "סַפְסֵילוֹ", "שֶׁלְגּוֹי", "בַשַּׁבָּת", "בְּעַכּוֹ.", "אָמְרוּ", "לוֹ.", "לֹא", "הָיוּ", "נוֹהֲגִין", "כֵּן", "לִהְיוֹת", "יוֹשְׁבִין", "עַל", "סַפְסֵילוֹ", "שֶׁלְגּוֹי", "בַשַּׁבָּת.", "וְלֹא", "רָצָה", "לוֹמַר", "לָהֶן.", "מוּתָּר", "לַעֲשׂוֹת", "כֵּן.", "אֶלָּא", "עָמַד", "וְהָלַךְ", "לוֹ."]
def paragraph10 : List String := ["מַעֲשֶׂה", "בִיהוּדָה", "וּבְהִלֵּל", "בָּנָיו", "שֶׁלְרַבָּן", "גַּמְלִיאֵל", "שֶׁנִּכְנְסוּ", "לִרְחוֹץ", "בַּמֶּרְחַץ", "בְּכָבוּל.", "אָמְרוּ", "לָהֶן.", "לֹא", "נָהֲגוּ", "כָּן", "לִהְיוֹת", "רוֹחֲצִין", "שְׁנֵי", "אַחִים", "כְּאַחַת.", "וְלֹא", "רָצוּ", "לוֹמַר.", "מוּתָּר", "כֵּן.", "אֶלָּא", "נִכְנְסוּ", "זֶה", "אַחַר", "זֶה.", "וְעוֹד", "שֶׁיָּצְאוּ", "לְטַיֵיל", "בְּקוֹרְדִּקֵיוֹת", "שֶׁלְזָהָב", "בְּלֵילֵי", "שַׁבָּת", "בְּבִירוֹ.", "אָמְרוּ", "לָהֶן.", "לֹא", "נָהֲגוּ", "כָּאן", "לִהְיוֹת", "מְטַיְילִין", "בְּקוֹרְדִּקֵיוֹת", "שֶׁלְזָהָב", "בַּשַּׁבָּת.", "וְלֹא", "רָצוּ", "לוֹמַר", "לָהֶן.", "מוּתָּר", "כֵּן.", "אֶלָּא", "שִׁילְּחוּ", "בְיַד", "עַבְדֵּיהֶן."]

def words : List String := paragraph9 ++ paragraph10
abbrev actsOpenly (permittedInLaw localCustomForbids : Bool) := permittedInLaw && !localCustomForbids
abbrev bathingTogether (brothersAtOnce : Nat) : Bool := decide (2 ≤ brothersAtOnce)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 6).take 2 = ["בְרַבָּן", "גַּמְלִיאֵל"]) else
  if p = «hillel-b-rabban-gamliel» then decide ((words.drop 40).take 1 = ["וּבְהִלֵּל"]) else
  if p = «rabbi-yehudah-nesia-(i)» then decide ((words.drop 39).take 1 = ["בִיהוּדָה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «hillel-b-rabban-gamliel» = true ∧
     inPassage «rabbi-yehudah-nesia-(i)» = true ∧
     (words.drop 8).take 6 = ["שֶׁיָּשַׁב", "לוֹ", "עַל", "סַפְסֵילוֹ", "שֶׁלְגּוֹי", "בַשַּׁבָּת"]) ∧
    (actsOpenly true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «hillel-b-rabban-gamliel» = true ∧
     inPassage «rabbi-yehudah-nesia-(i)» = true ∧
     (words.drop 53).take 4 = ["לִהְיוֹת", "רוֹחֲצִין", "שְׁנֵי", "אַחִים"]) ∧
    (bathingTogether 2 = true ∧ bathingTogether 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LocalCustomAndTheBench
