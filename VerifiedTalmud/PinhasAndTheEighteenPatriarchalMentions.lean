import VerifiedTalmud.Catalog
/-! 4:3:5. For the joint references to Abraham, Isaac and Jacob, removing one disputed case from the higher total and adding one to the lower give eighteen exactly for nineteen and seventeen. If discrepancies of the same size correct nineteen down and seventeen up, the size must be one and the common total must be eighteen. The passage identifies the excluded and included verses. -/
namespace Talmud.PinhasAndTheEighteenPatriarchalMentions
open Catalog

def words : List String := ["רִבִּי", "חֲנִינָא", "בְשֵׁם", "רִבִּי", "פִינְחָס", "כְּנֶגֶד", "שְׁמוֹנֶה", "עֶשְׂרֵה", "פְעָמִים", "שֶׁאָבוֹת", "כְּתוּבִין", "בַּתּוֹרָה.", "אַבְרָהָם", "יִצְחָק", "יַעֲקֹב.", "אִם", "יֹאמַר", "לָךְ", "אָדָם", "תְּשַׁע", "עֶשְׂרֵה", "הֵן", "אֱמוֹר", "לוֹ", "וְהִנֵּה", "יי", "נִצָּב", "עָלָיו", "לֵית", "הוּא", "מִינְהוֹן.", "אִם", "יֹאמַר", "לְָךְ", "אָדָם", "שְׁבַע", "עֶשְׂרֵה", "הֵן", "אֱמוֹר", "לוֹ", "וְיִקָּרֵא", "בָהֶם", "שְׁמִי", "וְשֵׁם", "אֲבוֹתַי", "אַבְרָהָם", "וְיִצְחָק", "מִינּוֹן."]

def corrected (raw remove add : Nat) := raw - remove + add

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pinchas» then decide ((words.drop 3).take 2 = ["רִבִּי", "פִינְחָס"]) else
  if p = «abraham» then decide ((words.drop 12).take 1 = ["אַבְרָהָם"]) else
  if p = «isaac» then decide ((words.drop 13).take 1 = ["יִצְחָק"]) else
  if p = «jacob» then decide ((words.drop 14).take 1 = ["יַעֲקֹב."]) else
  false

theorem textualCase (high low : Nat) :
    (inPassage «rabbi-pinchas» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 6).take 9 = ["שְׁמוֹנֶה", "עֶשְׂרֵה", "פְעָמִים", "שֶׁאָבוֹת", "כְּתוּבִין", "בַּתּוֹרָה.", "אַבְרָהָם", "יִצְחָק", "יַעֲקֹב."] ∧
     (words.drop 19).take 3 = ["תְּשַׁע", "עֶשְׂרֵה", "הֵן"] ∧
     (words.drop 35).take 3 = ["שְׁבַע", "עֶשְׂרֵה", "הֵן"]) ∧
    ((corrected high 1 0 = 18 ∧ corrected low 0 1 = 18) ↔ high = 19 ∧ low = 17) := by
  refine ⟨by decide, ?_⟩
  unfold corrected
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-pinchas» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 24).take 7 = ["וְהִנֵּה", "יי", "נִצָּב", "עָלָיו", "לֵית", "הוּא", "מִינְהוֹן."] ∧
     (words.drop 40).take 8 = ["וְיִקָּרֵא", "בָהֶם", "שְׁמִי", "וְשֵׁם", "אֲבוֹתַי", "אַבְרָהָם", "וְיִצְחָק", "מִינּוֹן."]) ∧
    (corrected 19 n 0 = corrected 17 0 n → n = 1 ∧ corrected 17 0 n = 18) := by
  refine ⟨by decide, ?_⟩
  unfold corrected
  omega

end Talmud.PinhasAndTheEighteenPatriarchalMentions
