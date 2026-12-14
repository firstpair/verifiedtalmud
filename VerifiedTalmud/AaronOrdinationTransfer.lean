import VerifiedTalmud.Catalog
/-! 1:1:12. Model Rabbi Idi’s reconciliation by tracking communal funding and subsequent transfer separately. In this model the two descriptions coincide only when donation and transfer both occur. -/
namespace Talmud.AaronOrdinationTransfer
open Catalog

def words : List String := ["מִילּוּאִים", "מָה", "הָיוּ.", "קָרְבַּן", "יָחִיד", "[אוֹ]", "קָרְבַּן", "צִיבּוּר.", "מִן", "מַה", "דִכְתִיב", "וַיִּסְמְכוּ", "אַהֲרֹן", "וּבָנָיו", "אֶת", "יְדֵיהֶם", "עַל", "רֹאשׁ", "הָאָיִל.", "הָדָא", "אָמְרָה.", "קָרְבַּן", "יָחִיד.", "וְהָתַּנֵּי.", "קָרְבַּן", "צִיבּוּר.", "אָמַר", "רִבִּי", "אִידִי.", "נִתְנַדְּבוּ", "צִיבּוּר", "וּמְסָרוּם", "לָהֶם.", "מִילּוּאִים", "מֵאֵיכָן", "לָמְדוּ.", "מִן", "הַקָּרְבָּנוֹת", "אוֹ", "מִמַּעֲשֵׂה", "בְרֵאשִׂית.", "אִין", "תֵּימַר.", "מִן", "הַקָּרְבָּנוֹת.", "הַלַּיְלָה", "הוֹלֵךְ", "אַחַר", "הַיּוֹם.", "אִין", "תֵּימַר.", "מִמַּעֲשֵׂה", "בְרֵאשִׁית.", "הַיּוֹם", "הוֹלֵךְ", "אַחַר", "הַלַּיְלָה.", "אִין", "תֵּימַר.", "מִן", "הַקָּרְבָּנוֹת.", "לַיְלָה", "אַחֲרוֹן", "אֵין", "לוֹ", "יוֹם.", "אִין", "תֵּימַר.", "מִמַּעֲשֵׂה", "בְרֵאשִׁית.", "יוֹם", "רִאשׁוֹן", "אֵין", "לוֹ", "לַיְלָה."]

abbrev communalOriginPrivateOffering (donated transferred : Bool) := donated && transferred

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 12).take 1 = ["אַהֲרֹן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 11).take 8 = ["וַיִּסְמְכוּ", "אַהֲרֹן", "וּבָנָיו", "אֶת", "יְדֵיהֶם", "עַל", "רֹאשׁ", "הָאָיִל."] ∧
     (words.drop 29).take 4 = ["נִתְנַדְּבוּ", "צִיבּוּר", "וּמְסָרוּם", "לָהֶם."]) ∧
    (communalOriginPrivateOffering true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (d t : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 21).take 2 = ["קָרְבַּן", "יָחִיד."] ∧
     (words.drop 6).take 2 = ["קָרְבַּן", "צִיבּוּר."]) ∧
    (communalOriginPrivateOffering d t = true ↔ d = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

end Talmud.AaronOrdinationTransfer
