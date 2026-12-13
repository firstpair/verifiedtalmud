import VerifiedTalmud.Catalog
/-! 4:1:13. Assume any number of ordinary exchanges followed by exactly the one substitution. Count baskets and lambs, without placing a value on either. The exceptional exchange is included once in the count. There is a unique ordinary count for each attainable total. -/
namespace Talmud.LeviInterruptedExchange
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "לֵוִי", "אַף", "בִּימֵי", "מַלְכוּת", "רִשְׁעָה", "הַזֹּאת", "הָיוּ", "מְשַׁלְשְׁלִין", "לָהֶן", "שְׁתֵּי", "קוּפּוֹת", "שֶׁל", "זָהָב", "וְהָיוּ", "מַעֲלִין", "לָהֶן", "שְׁנֵי", "כְּבָשִׂים.", "וּבְסוֹף", "שִׁלְשְׁלוּ", "לָהֶם", "שְׁתֵּי", "קוּפּוֹת", "שֶׁל", "זָהָב", "וְעָלוּ", "לָהֶן", "שְׁנֵי", "חֲזִירִין.", "לא", "הִסְפִּיקוּ", "לְהַגִּיעַ", "לְחַצִּי", "חוֹמָה", "עַד", "שֶׁנָּעַץ", "הַחֲזִיר", "בַּחוֹמָה", "וְנִזְדַּעְזְעָה", "הַחוֹמָה", "וְקָפַץ", "אַרְבָּעִים", "פַּרְסָה", "מֵאֶרֶץ", "יִשְׂרָאֵל.", "בְּאוֹתָהּ", "שָׁעָה", "גָּרְמוּ", "הָעֲווֹנוֹת", "וּבָטֵל", "הַתָּמִיד", "וְחָרֵב", "הַבַּיִת."]

def baskets (regular : Nat) := 2 * (regular + 1)
def lambs (regular : Nat) := 2 * regular

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 2).take 1 = ["לֵוִי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 11).take 4 = ["שְׁתֵּי", "קוּפּוֹת", "שֶׁל", "זָהָב"] ∧
     (words.drop 18).take 2 = ["שְׁנֵי", "כְּבָשִׂים."] ∧
     (words.drop 29).take 2 = ["שְׁנֵי", "חֲזִירִין."]) ∧
    (baskets n - lambs n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold baskets lambs
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 15).take 5 = ["וְהָיוּ", "מַעֲלִין", "לָהֶן", "שְׁנֵי", "כְּבָשִׂים."] ∧
     (words.drop 20).take 7 = ["וּבְסוֹף", "שִׁלְשְׁלוּ", "לָהֶם", "שְׁתֵּי", "קוּפּוֹת", "שֶׁל", "זָהָב"]) ∧
    (baskets a = baskets b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold baskets
  omega

end Talmud.LeviInterruptedExchange
