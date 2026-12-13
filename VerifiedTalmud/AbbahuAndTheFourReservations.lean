import VerifiedTalmud.Catalog
/-! 1:4:7. Count the complete negative verdict and the repeated reservation verb. Each appears four times. The last refusal precedes the first reservation. Every reservation occurs before the question about selling the airspace. The final two examples using detachment follow the question. -/
namespace Talmud.AbbahuAndTheFourReservations
open Catalog

def words : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "הַמּוֹכֵר", "מַעְשְׂרוֹת", "שָׂדֵהוּ", "לַחֲבֵירוֹ", "לֹא", "עָשָׂה", "כְלוּם.", "וְלַד", "שִׁפְחָתוֹ", "שֶׁל", "חֲבֵירוֹ", "לֹא", "עָשָׂה", "כְלוּם.", "עוּבְּרֵי", "בְהֶמְתּוֹ", "לַחֲבֵירוֹ", "לֹא", "עָשָׂה", "כְלוּם.", "אַוֵּיר", "חֳרֵבָתוֹ", "לַחֲבֵירוֹ", "לֹא", "עָשָׂה", "כְלוּם.", "אֶלָּא", "מוֹכֵר", "שָׂדֵהוּ", "וּמְשַׁיֵיר", "מַעְשְׂרוֹתֶיהָ.", "מוֹכֵר", "לוֹ", "שִׁפְחָה", "וּמְשַׁיֵיר", "לוֹ", "וְולָדָהּ.", "מוֹכֵר", "לוֹ", "בְהֵמָה", "וּמְשַׁיֵיר", "לוֹ", "וְולָדָהּ.", "מוֹכֵר", "לוֹ", "חוֹרֵבָה", "וּמְשַׁיֵיר", "לוֹ", "אַוֵּירָהּ.", "וְהֵיךְ", "אֵיפְשַׁר", "לוֹ", "לָאָדָם", "לִמְכּוֹר", "אַוֵּיר", "חֳרֵבָתוֹ", "לַחֲבֵירוֹ.", "תִּיפְתָּר", "בְּאוֹמֵר", "לוֹ.", "תְּלוֹשׁ", "מִן", "הֶחֳרֵבָה", "הַזּוֹ", "שֶׁתִּקְנֶה", "אֶחָד", "מֵעֶשֶׂר", "שֶׁבָּהּ.", "וְכָא", "קַרְקַע", "לְפָנָיו", "שֶׁהוּא", "אוֹמֵר", "לוֹ.", "תְּלוֹשׁ", "מִן", "הַקַּרְקַע", "הַזֶּה", "שֶׁיִּקָּנֶה", "לָךְ", "אֶחָד", "מֵעֶשֶׂר", "שֶׁבּוֹ."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 11).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula
def reservations := ((words.map letters).zipIdx.filter (fun x => x.1 == "ומשייר".toList)).map Prod.snd

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 4 = ["הַמּוֹכֵר", "מַעְשְׂרוֹת", "שָׂדֵהוּ", "לַחֲבֵירוֹ"] ∧
     (words.drop 27).take 3 = ["אַוֵּיר", "חֳרֵבָתוֹ", "לַחֲבֵירוֹ"] ∧
     (words.drop 33).take 5 = ["אֶלָּא", "מוֹכֵר", "שָׂדֵהוּ", "וּמְשַׁיֵיר", "מַעְשְׂרוֹתֶיהָ."]) ∧
    (hits.length = 4 ∧ reservations.length = 4 ∧ hits.getLast?.getD 0 + 3 ≤ reservations.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 50).take 6 = ["מוֹכֵר", "לוֹ", "חוֹרֵבָה", "וּמְשַׁיֵיר", "לוֹ", "אַוֵּירָהּ."] ∧
     (words.drop 56).take 4 = ["וְהֵיךְ", "אֵיפְשַׁר", "לוֹ", "לָאָדָם"] ∧
     (words.drop 81).take 4 = ["תְּלוֹשׁ", "מִן", "הַקַּרְקַע", "הַזֶּה"]) ∧
    ((reservations ++ [56, 67, 81]).Pairwise (· < ·)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbahuAndTheFourReservations
