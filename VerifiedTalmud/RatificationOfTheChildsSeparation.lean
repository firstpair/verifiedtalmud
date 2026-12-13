import VerifiedTalmud.Catalog
/-! 1:1:13. In the example attached to Rabbi Yehuda, with assent following the child’s action, the two dates for recognizing the separation make a difference exactly between action and assent. An observation that would distinguish prospective from retroactive recognition exists precisely if assent came strictly later than the original act. -/
namespace Talmud.RatificationOfTheChildsSeparation
open Catalog

def words : List String := ["מָאן", "תָּאנֵי", "קָטָן", "דְּלֹא", "כְרִבִּי", "יוּדָה", "דְתַנֵּי", "קָטָן", "שֶׁהִנִּיחוֹ", "אָבִיו", "בְּמִקְשָׁה", "וְהָיָה", "תוֹרֵם", "וְאָבִיו", "מוֹכֵר", "עַל", "יָדָיו", "תְּרוּמָתוֹ", "תְרוּמָה.", "לֹא", "הוּא", "שֶׁתּוֹרֵם", "אֶלָּא", "אָבִיו", "הוּא", "שֶׁאִימֵּן", "עַל", "יָדוֹ.", "בָּא", "אָבִיו", "וְאִמֵּן", "עַל", "יָדוֹ", "לְמַפְרֵעַ", "נַעֲשֵׂית", "תְּרוּמָה.", "אוֹ", "מִיכָּן", "וְלָבֹא.", "אָמַר", "רִבִּי", "שַׁמַּי", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "הֲרֵי", "שֶׁבָּא", "בַּעַל", "הַבַּיִת", "וּמְצָאוֹ", "עוֹמֵד", "בְתוֹךְ", "שֶׁלּוֹ", "אוֹמֵר", "לוֹ", "לְקוֹט", "לָךְ", "מִן", "הַיָּפִים", "הָאֵילּוּ", "אִם", "הָיוּ", "יָפִים", "אֵינוֹ", "חוֹשֵׁשׁ", "מִשּׁוּם", "גֶּזֶל", "וְאִם", "לָאו", "חוֹשֵׁשׁ", "מִשּׁוּם", "גֶּזֶל.", "וְאִם", "הָיָה", "לוֹקֵט", "וְנוֹתֵן", "לוֹ", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "אֵינוֹ", "חוֹשֵׁשׁ", "מִשּׁוּם", "גֶּזֶל.", "אִית", "לָךְ", "מֵימַר", "לְמַפְרֵעַ", "נַעֲשֵׂית", "תְּרוּמָה", "לֹא", "מִיכָּן", "וְלָבֹא.", "וְאוּף", "הָכָא", "מִיכָּן", "וְלָבֹא", "נַעֲשֵׂית", "תְּרוּמָה."]

def effective (retroactive : Bool) (act assent now : Nat) := if retroactive then act ≤ now else assent ≤ now

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["כְרִבִּי", "יוּדָה"]) else
  false

theorem textualCase (a b t : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 11 = ["בָּא", "אָבִיו", "וְאִמֵּן", "עַל", "יָדוֹ", "לְמַפְרֵעַ", "נַעֲשֵׂית", "תְּרוּמָה.", "אוֹ", "מִיכָּן", "וְלָבֹא."]) ∧
    (a ≤ b → ((effective true a b t ∧ ¬ effective false a b t) ↔ a ≤ t ∧ t < b)) := by
  refine ⟨by decide, ?_⟩
  simp [effective]

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 94).take 6 = ["וְאוּף", "הָכָא", "מִיכָּן", "וְלָבֹא", "נַעֲשֵׂית", "תְּרוּמָה."]) ∧
    ((∃ t, effective true a b t ∧ ¬ effective false a b t) ↔ a < b) := by
  refine ⟨by decide, ?_⟩
  simp only [effective, ite_true, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨t,h,k⟩
    omega
  · intro h
    exact ⟨a,by omega,by omega⟩

end Talmud.RatificationOfTheChildsSeparation
