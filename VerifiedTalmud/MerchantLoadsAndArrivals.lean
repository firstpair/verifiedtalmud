import VerifiedTalmud.Catalog
/-! 2:1:7. Under the repeated-delivery reading Rabbi Yona tests, three loads on one occasion fail the criterion that three successive deliveries meet. Counting prospectively, a delivery that first establishes merchant status follows exactly two previous deliveries. Rabbi Yona leaves the alternative of retroactive status open. -/
namespace Talmud.MerchantLoadsAndArrivals
open Catalog

def words : List String := ["אֵי", "זֶהוּ", "הַתַּגָּר.", "כָּל", "שֶׁהֵבִיא", "וְשִׁנָּה", "וְשִׁילֵּשׁ.", "רִבִּי", "יוֹנָה", "בְּעֵי", "הֵבִיא", "שְׁלֹשָׁה", "מַשּׂוּאִין", "כְּאַחַת", "אֵין", "זֶה", "תַּגָּר.", "זֶה", "אַחַר", "זֶה", "תַּגָּר.", "רִבִּי", "יוֹנָה", "בְּעֵי", "לְמַפְרֵיעוֹ", "הוּא", "נַעֲשֶׂה", "תַּגָּר", "אוֹ", "מִיכָּן", "וּלְהַבָּא.", "מַה", "נַפְקָא", "מִבֵּינֵיהוֹן.", "בָּא", "וְהִתְקִין.", "אִין", "תֵּימַר", "מִיכָּן", "וּלְהַבָּא", "מְעַשֵּׂר", "זֶה", "עַל", "זֶה.", "רִבִּי", "מָנָא", "בְּעֵי", "הוּא", "וּבְנוֹ", "וּפוֹעֲלוֹ", "מַהוּ", "שֶׁיִּצְטָרְפוּ", "לִשְׁלֹשָׁה", "מַשּׂוּאִין", "כְּאַחַת.", "רִבִּי", "יוֹנָה", "בְּעֵי", "סְפִינָה", "הַבָּאָה", "מֵרוֹמֵי", "כַּמָּה", "מִינִין", "יֵשׁ", "בָּהּ", "אַתְּ", "רוֹאֶה", "אוֹתָהּ", "כְּאִילּוּ", "אֶחָד."]

def repeated (visits : Nat) := 3 ≤ visits

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 7).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (loads : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 3).take 4 = ["כָּל", "שֶׁהֵבִיא", "וְשִׁנָּה", "וְשִׁילֵּשׁ."] ∧
     (words.drop 10).take 11 = ["הֵבִיא", "שְׁלֹשָׁה", "מַשּׂוּאִין", "כְּאַחַת", "אֵין", "זֶה", "תַּגָּר.", "זֶה", "אַחַר", "זֶה", "תַּגָּר."]) ∧
    (loads = 3 → ¬ repeated 1 ∧ repeated loads) := by
  refine ⟨by decide, ?_⟩
  unfold repeated
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 24).take 7 = ["לְמַפְרֵיעוֹ", "הוּא", "נַעֲשֶׂה", "תַּגָּר", "אוֹ", "מִיכָּן", "וּלְהַבָּא."]) ∧
    ((¬ repeated n ∧ repeated (n+1)) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold repeated
  omega

end Talmud.MerchantLoadsAndArrivals
