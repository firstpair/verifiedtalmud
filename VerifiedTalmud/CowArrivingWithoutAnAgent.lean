import VerifiedTalmud.Catalog
/-! 4:3:5. Rabbi Yoḥanan offers an alternative to the reading proposed by Rabbi Elazar. Without leading or pulling, the cited rule requires both a call and the animal following it. Whether the cow follows the caller changes the result under the quoted rule only if neither of the two other acts has already taken place. -/
namespace Talmud.CowArrivingWithoutAnAgent
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן", "הַשּׁוֹאֵל", "אֶת", "הַפָּרָה", "וְשִׁילְּחָה", "לוֹ", "בְּיַד", "בְּנוֹ", "בְּיַד", "עַבְדּוֹ", "בְּיַד", "שְׁלוּחוֹ.", "לֵית", "הָדָא", "אָמְרָה", "שֶׁהָעֶבֶד", "זָכָה", "מֵרַבּוֹ", "לְאַחֵר.", "אָמַר", "רִבִּי", "לָעְזָר", "תִּיפְתָּר", "בְּעֶבֶד", "עִבְרִי.", "אָמַר", "רִבִּי", "יוֹחָנָן", "אֲפִילוּ", "תִּיפְתְּרִינֵיהּ", "בְּעֶבֶד", "כְּנַעֲנִי", "תִּיפְתָּר", "בְּאוֹמֵר", "לוֹ", "פְּתַח", "לָהּ", "וְהִיא", "בָּאָה", "מֵאֵילֶיהָ.", "וְתַנֵּי", "כֵן", "הִנְהִיגָהּ", "הִמְשִׁיכָהּ", "קָרָא", "לָהּ", "וּבָאָת", "אֲחֲרָיו", "נִתְחַיֵיב", "לָהּ", "לְשַׁלֵּם", "כְּשׁוֹאֵל."]

def independentGround (led pulled called came : Bool) := led || pulled || (called && came)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 21).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem textualCase (c a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 36).take 5 = ["פְּתַח", "לָהּ", "וְהִיא", "בָּאָה", "מֵאֵילֶיהָ."] ∧
     (words.drop 45).take 8 = ["קָרָא", "לָהּ", "וּבָאָת", "אֲחֲרָיו", "נִתְחַיֵיב", "לָהּ", "לְשַׁלֵּם", "כְּשׁוֹאֵל."]) ∧
    (independentGround false false c a = true ↔ c = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem consequence (l p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 41).take 8 = ["וְתַנֵּי", "כֵן", "הִנְהִיגָהּ", "הִמְשִׁיכָהּ", "קָרָא", "לָהּ", "וּבָאָת", "אֲחֲרָיו"]) ∧
    (independentGround l p true true ≠ independentGround l p true false ↔ l = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

end Talmud.CowArrivingWithoutAnAgent
