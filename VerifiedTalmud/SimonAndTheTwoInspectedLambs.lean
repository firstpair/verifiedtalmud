import VerifiedTalmud.Catalog
/-! 4:1:12. Count only suitable lambs toward the reported pair, keeping the two baskets and number of animals delivered fixed. Replacing both lambs with kids leaves a shortfall precisely when fewer than two inspected lambs are available in reserve. Compare drawing one animal from the chamber with drawing both. Both are necessary and sufficient for the pair exactly if the delivery supplied no eligible animal. This does not infer the number used in the morning rite alone. -/
namespace Talmud.SimonAndTheTwoInspectedLambs
open Catalog

def words : List String := ["אִי", "מֵעֵדוּת", "לָמַד", "רִבִּי", "יוּדָה", "דָּמַר", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶן", "לֵוִי", "בִּימֵי", "מַלְכוּת", "יָוָן", "הָיוּ", "מְשַׁלְשְׁלִין", "לָהֶן", "שְׁתֵּי", "קוּפּוֹת", "שֶׁל", "זָהָב", "וְהָיוּ", "מַעֲלִין", "לָהֶן", "שְׁנֵי", "טְלָיִים.", "פַּעַם", "אַחַת", "שִׁילְשְׁלוּ", "לָהֶן", "שְׁתֵּי", "קוּפּוֹת", "שֶׁל", "זָהָב", "וְהָיוּ", "מַעֲלִין", "לָהֶן", "שְׁנֵי", "גְדָיִים.", "בְּאוֹתָהּ", "שָׁעָה", "הֵאִיר", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "עֵינֵיהֶם", "וּמָצְאוּ", "שְׁנֵי", "טְלָיִים", "מְבוּקָּרִים", "בְּלִשְׁכַּת", "הַטְּלָאִים.", "עַל", "אוֹתָהּ", "שָׁעָה", "הֵעִיד", "רִבִּי", "יוּדָה", "בַּר", "אַבָּא", "עַל", "תָּמִיד", "שֶׁל", "שַׁחַר", "שֶׁקָּרֵב", "בְּאַרְבַּע", "שָׁעוֹת."]

def shortfall (delivered reserve : Nat) := 2-(delivered+reserve)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((words.drop 6).take 2 = ["רִבִּי", "סִימוֹן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 9).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶן", "לֵוִי"]) else
  false

theorem textualCase (r : Nat) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 23).take 5 = ["וְהָיוּ", "מַעֲלִין", "לָהֶן", "שְׁנֵי", "טְלָיִים."] ∧
     (words.drop 36).take 5 = ["וְהָיוּ", "מַעֲלִין", "לָהֶן", "שְׁנֵי", "גְדָיִים."] ∧
     (words.drop 48).take 4 = ["וּמָצְאוּ", "שְׁנֵי", "טְלָיִים", "מְבוּקָּרִים"]) ∧
    (shortfall 0 r ≠ shortfall 2 r ↔ r < 2) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 48).take 6 = ["וּמָצְאוּ", "שְׁנֵי", "טְלָיִים", "מְבוּקָּרִים", "בְּלִשְׁכַּת", "הַטְּלָאִים."] ∧
     (words.drop 19).take 4 = ["שְׁתֵּי", "קוּפּוֹת", "שֶׁל", "זָהָב"]) ∧
    ((shortfall n 1 ≠ 0 ∧ shortfall n 2 = 0) ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall
  omega

end Talmud.SimonAndTheTwoInspectedLambs
