import VerifiedTalmud.Catalog
/-! 3:1:4. Rabbi Yirmeya’s simultaneous case has no intervening time with only one death recorded. Conversely, the absence of such a time in either direction forces simultaneity in this discrete model. In the successive case, the interval in which only the first death has occurred cannot overlap the interval for the reverse order, even at different observation times. The legal question put to Rabbi Yoḥanan remains separate. -/
namespace Talmud.YirmeyaAndTheOrderOfDeaths
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "חֲנִינָה", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "הָכָא", "אַתְּ", "אָמַר.", "מֵתָה", "יְבִמְתּוֹ", "מוּתָּר", "בְּאִשְׁתּוֹ.", "מֵתָה", "אִשְׁתּוֹ", "מוּתָּר", "בִּיבִמְתּוֹ.", "וְהָכָא", "אַתְּ", "אָמַר", "אָכֵין.", "אָמַר", "לֵיהּ.", "אֵינִי", "יוֹדֵעַ", "טַעַם", "אֲחָיוֹת", "מָה", "הֵן.", "רִבִּי", "בָּא", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "אֵינִי", "יוֹדֵעַ", "טַעַם", "אֲחָיוֹת", "יְבָמוֹת", "מַה", "הֵן.", "רִבִּי", "הִילָא", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "לֹא", "דוֹמֶה", "אִיסּוּר", "אֲחָיוֹת", "יְבָמוֹת", "לְאִיסּוּר", "אֲחָיוֹת", "שֶׁאֵינָן", "יְבָמוֹת.", "אָמַר", "רִבִּי", "יִרְמְיָה.", "תִּיפְתָּר", "שֶׁנָּפַל", "הַבַּיִת", "עַל", "שְׁנֵיהֶן", "כְּאַחַת.", "רִבִּי", "יוֹסֵה", "בָּעֵי.", "אִם", "בְּשֶׁנָּפַל", "הַבַּיִת", "עַל", "שְׁנֵיהֶן", "כְּאַחַת", "בְּדָא", "אָמַר", "רִבִּי", "יוֹחָנָן.", "אֵינִי", "יוֹדֵע", "טַעַם", "אֲחָיוֹת", "יְבָמוֹת", "[מָהֵן].", "אֶלָּא", "בְּשֶׁמֵּתוּ", "זֶה", "אַחַר", "זֶה.", "הֲווֹן", "בָּעֵיי", "מֵימַר.", "מַה", "צְרִיכָה", "לְרִבִּי", "יוֹחָנָן", "מֵתָה", "הַשְּׁנִיָיה", "לָמָּה", "אֵינוֹ", "מוּתָּר", "בָּרִאשׁוֹנָה.", "אֲבָל", "אִם", "מֵתָה", "הָרִאשׁוֹנָה", "יְהֵא", "אָסוּר", "בַּשְּׁנִיָיה.", "אָמַר", "רִבִּי", "[יוּדָן].", "הִיא", "דָא", "הִיא", "דָא.", "צְרִיכָה", "לֵיהּ.", "וְלֵית", "זִיקָה", "כְּלוּם.", "אִילּוּ", "שְׁלֹשָׁה", "אַחִין.", "שְׁנַיִם", "מֵאָב", "וְלֹא", "מֵאֵם.", "שְׁנַיִם", "מֵאֵם", "וְלֹא", "מֵאָב.", "מֵת", "בְּנוֹ", "שֶׁלָּאָב", "תְּחִילָּה.", "לֹא", "הִסְפִּיק", "הַשֵּׁינִי", "לְהַחֲלִיץ", "וּלְיַיבֵּם", "עַד", "שֶׁמֵּת", "וְנָפְלָה", "לִפְנֵי", "אָחִיו", "מֵאִמּוֹ.", "שֶׁמָּא", "אֵינוֹ", "מוּתָּר", "בָּהּ.", "אִין", "מַאֲמָר", "זִיקָה", "כְּלוּם.", "יְהֵא", "אָסוּר", "בָּהּ", "מִשּׁוּם", "אֵשֶׁת", "אָחִיו", "מֵאִמּוֹ."]

def firstOnly (a b now : Nat) := a ≤ now ∧ now < b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 62).take 2 = ["רִבִּי", "יִרְמְיָה."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 64).take 6 = ["תִּיפְתָּר", "שֶׁנָּפַל", "הַבַּיִת", "עַל", "שְׁנֵיהֶן", "כְּאַחַת."] ∧
     (words.drop 89).take 5 = ["אֶלָּא", "בְּשֶׁמֵּתוּ", "זֶה", "אַחַר", "זֶה."]) ∧
    ((¬ ∃ t, firstOnly a b t ∨ firstOnly b a t) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold firstOnly
  constructor
  · intro h
    have ha : ¬ (a ≤ a ∧ a < b) := fun k => h ⟨a,Or.inl k⟩
    have hb : ¬ (b ≤ b ∧ b < a) := fun k => h ⟨b,Or.inr k⟩
    omega
  · rintro rfl ⟨t,h⟩
    omega

theorem consequence (a b t u : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 101).take 6 = ["מֵתָה", "הַשְּׁנִיָיה", "לָמָּה", "אֵינוֹ", "מוּתָּר", "בָּרִאשׁוֹנָה."] ∧
     (words.drop 107).take 7 = ["אֲבָל", "אִם", "מֵתָה", "הָרִאשׁוֹנָה", "יְהֵא", "אָסוּר", "בַּשְּׁנִיָיה."]) ∧
    (firstOnly a b t → ¬ firstOnly b a u) := by
  refine ⟨by decide, ?_⟩
  unfold firstOnly
  omega

end Talmud.YirmeyaAndTheOrderOfDeaths
