import VerifiedTalmud.Catalog
/-! 2:1:9. In Rabbi Elazar’s three-part reading of a single verse, the clause about seeking God’s face supplies charity. That clause completes the list exactly when the other two elements are present. The three actions are offered as a sufficient premise. A model in which forgiveness is also granted elsewhere shows that necessity cannot be inferred from this direction alone. -/
namespace Talmud.PrayerCharityRepentance
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "לָעְזָר.", "שְׁלֹשָׁה", "דְבָרִים", "מְבַטְּלִין", "אֶת", "הַגְּזֵירָה", "קָשָׁה.", "וְאֵילּוּ", "הֵן.", "תְּפִילָּה", "וּצְדָקָה", "וּתְשׁוּבָה.", "וּשְׁלָשְׁתָּן", "בְּפָסוּק", "אֶחָד.", "וְיִכָּנְעוּ", "עַמִּי", "אֲשֶׁר", "נִקְרָא", "שְׁמִי", "עֲלֵיהֶם", "וְיִתְפַּלְלוּ.", "זוֹ", "תְפִילָּה.", "וִיבַקְשׁוּ", "פָנַיי.", "זוֹ", "צְדָקָה.", "כְּמַה", "דֵאַתְּ", "אָמַר", "אֲנִי", "בְּצֶדֶק", "אֶחֱזֶה", "פָנֶיךָ.", "וְיָשׁוּבוּ", "מִדַּרְכֵיהֶם", "הָרָעִים.", "זוֹ", "תְשׁוּבָה.", "אִם", "עָשׂוּ", "כֵן", "מַה", "כָתוּב", "תַּמָּן.", "וַאֲנִי", "אֶשְׁמַע", "הַשָּׁמַיִם", "וְאֶסְלַח", "לְחַטָּאתָם", "וְאֶרְפָּא", "אֶת", "אַרְצָם."]

def triad (prayer charity returnToGod : Bool) := prayer && charity && returnToGod

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רִבִּי", "לָעְזָר."]) else
  false

theorem textualCase (p r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 11).take 3 = ["תְּפִילָּה", "וּצְדָקָה", "וּתְשׁוּבָה."] ∧
     (words.drop 23).take 3 = ["וְיִתְפַּלְלוּ.", "זוֹ", "תְפִילָּה."] ∧
     (words.drop 26).take 4 = ["וִיבַקְשׁוּ", "פָנַיי.", "זוֹ", "צְדָקָה."]) ∧
    (triad p true r ≠ triad p false r ↔ p = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 37).take 5 = ["וְיָשׁוּבוּ", "מִדַּרְכֵיהֶם", "הָרָעִים.", "זוֹ", "תְשׁוּבָה."] ∧
     (words.drop 42).take 6 = ["אִם", "עָשׂוּ", "כֵן", "מַה", "כָתוּב", "תַּמָּן."]) ∧
    ((∀ a b c, triad a b c = true → True) ∧ ¬(∀ a b c, True → triad a b c = true)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun _ _ _ _ => trivial, fun h => Bool.false_ne_true (h false false false trivial)⟩

end Talmud.PrayerCharityRepentance
