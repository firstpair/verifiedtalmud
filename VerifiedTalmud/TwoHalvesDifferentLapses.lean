import VerifiedTalmud.Catalog
/-! 7:1:14. In Rabbi Mana’s comparison, measuring in half units separates the numerical threshold from the open question about combining different kinds of inadvertence. The proposed tests for combining differ exactly when the lapses differ and the amounts together reach the threshold. This applies to either example after choosing its half unit. -/
namespace Talmud.TwoHalvesDifferentLapses
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "חֲנַנְיָה.", "לֹא", "אָמַר", "כֵּן", "אֶלָּא.", "קָצַר", "חֲצִי", "גְרוֹגֶרֶת", "בַּשַּׁחֲרִית", "בִּזְדוֹן", "שַׁבָּת", "וּבְשִׁגְגַת", "מְלָאכוֹת.", "וַחֲצִי", "גְרוֹגֶרֶת", "בֵּין", "הָעַרְבַּיִם", "בְּשִׁגְגַת", "שַׁבָּת", "וּבִזְדוֹן", "מְלָאכוֹת.", "שְׁגָגוֹת", "שֶׁבּוֹ", "וּשְׁגָגוֹת", "שֶׁבּוֹ", "מָהוּ", "שֶׁיִּצְטָרְפוּ.", "אָמַר", "רִבִּי", "מָנָא.", "אַף", "עַל", "גַּו", "דְּלֹא", "אָמַר", "רִבִּי", "יוֹסֵה", "דָא", "מִילְּתָא", "אָמַר", "דִּכְוָותֵיהּ.", "אָכַל", "חֲצִי", "זַיִת", "בְּדֵיעַת", "הַקּוֹדֶשׁ", "וּבְהֶעֱלֵם", "טוּמְאָה.", "וַחֲצִי", "זַיִת", "בְּעֶלֶם", "הַקּוֹדֶשׁ", "וּבִידִיעַת", "הַטּוּמְאָה.", "הֶעֱלֵם", "שֶׁבּוֹ", "וְהֶעֱלֵם", "שֶׁבּוֹ", "מָהוּ", "שֶׁיִּצְטָרְפוּ."]

def combine (same allowDifferent : Bool) (a b : Nat) := (same || allowDifferent) = true ∧ 2 ≤ a+b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 30).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 8).take 7 = ["חֲצִי", "גְרוֹגֶרֶת", "בַּשַּׁחֲרִית", "בִּזְדוֹן", "שַׁבָּת", "וּבְשִׁגְגַת", "מְלָאכוֹת."] ∧
     (words.drop 15).take 8 = ["וַחֲצִי", "גְרוֹגֶרֶת", "בֵּין", "הָעַרְבַּיִם", "בְּשִׁגְגַת", "שַׁבָּת", "וּבִזְדוֹן", "מְלָאכוֹת."]) ∧
    (combine false a 1 1 ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  simp [combine]

theorem consequence (s : Bool) (a b : Nat) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 43).take 7 = ["אָכַל", "חֲצִי", "זַיִת", "בְּדֵיעַת", "הַקּוֹדֶשׁ", "וּבְהֶעֱלֵם", "טוּמְאָה."] ∧
     (words.drop 50).take 6 = ["וַחֲצִי", "זַיִת", "בְּעֶלֶם", "הַקּוֹדֶשׁ", "וּבִידִיעַת", "הַטּוּמְאָה."]) ∧
    ((combine s true a b ∧ ¬ combine s false a b) ↔ s = false ∧ 2 ≤ a+b) := by
  refine ⟨by decide, ?_⟩
  cases s <;> simp [combine]

end Talmud.TwoHalvesDifferentLapses
