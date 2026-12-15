import VerifiedTalmud.Catalog
/-! 1:3:3–4. Count ordinary entry first and Yom Kippur immersions second. The two readings redistribute the same five. Count distinct terms in the Hebrew list. The found version explicitly adds the goat discussed by Rebbi Abba of Carthage. -/
namespace Talmud.EasternGateAndTheMissingGoat
open Catalog

def paragraph3 : List String := ["מַעֲמִידִין", "אוֹתוֹ", "בְּשַׁעַרֵי", "מִזְרָח.", "אֵיכָן", "הָיוּ", "מַעֲמִידִין", "אוֹתוֹ.", "מִבִּפְנִים", "אוֹ", "מִבַּחוּץ.", "אִין", "תֵּימַר.", "מִבִּפְנִים.", "כַּיי", "דְתַנִּינָן", "תַּמָּן.", "חָמֵשׁ", "טְבִילוֹת", "הָיָה", "שָׁם", "בְּאוֹתוֹ", "הַיּוֹם.", "אַחַת", "שֶׁלֹּא", "הָיָה", "אָדָם", "נִכְנָס", "לָעֲזָרָה", "לָעֲבוֹדָה", "אֲפִילּוּ", "טָהוֹר", "עַד", "שֶׁיְּהֵא", "טוֹבֵל.", "וְאַרְבַּע", "מַחְמַת", "יוֹם", "הַכִּיפּוּרִים.", "אִין", "תֵּימַר.", "מִבַּחוּץ.", "כּוּלְּהֹן", "מַחְמַת", "יוֹם", "הַכִּיפּוּרִים."]
def paragraph4 : List String := ["מַעֲבִירִין", "לְפָנָיו", "פָּרִים", "וְאֵלִים", "וּכְבָשִׂים.", "וְלָמָּה", "לֹא", "אָמַר.", "שָׂעִיר.", "אָמַר", "רִבִּי", "בָּא", "קַרְטִיגֵנָא.", "בְּלֹא", "כָךְ", "אֵינוֹ", "זְקוּק", "לְהֶעָרוֹת.", "אַשְׁכַּח", "תַּנֵּי.", "וְשָׂעִיר."]

def words : List String := paragraph3 ++ paragraph4
abbrev immersions (inside : Bool) : Nat × Nat := if inside then (1,4) else (0,5)
abbrev animals (variant : Bool) : Nat := 3 + if variant then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-from-carthage» then decide ((words.drop 56).take 3 = ["רִבִּי", "בָּא", "קַרְטִיגֵנָא."]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rebbi-abba-from-carthage» = true ∧
     (words.drop 8).take 3 = ["מִבִּפְנִים", "אוֹ", "מִבַּחוּץ."] ∧
     (words.drop 17).take 6 = ["חָמֵשׁ", "טְבִילוֹת", "הָיָה", "שָׁם", "בְּאוֹתוֹ", "הַיּוֹם."] ∧
     (words.drop 35).take 4 = ["וְאַרְבַּע", "מַחְמַת", "יוֹם", "הַכִּיפּוּרִים."] ∧
     (words.drop 42).take 4 = ["כּוּלְּהֹן", "מַחְמַת", "יוֹם", "הַכִּיפּוּרִים."]) ∧
    ((immersions i).1 + (immersions i).2 = 5 ∧ immersions i ≠ immersions (!i)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rebbi-abba-from-carthage» = true ∧
     (words.drop 46).take 5 = ["מַעֲבִירִין", "לְפָנָיו", "פָּרִים", "וְאֵלִים", "וּכְבָשִׂים."] ∧
     (words.drop 51).take 4 = ["וְלָמָּה", "לֹא", "אָמַר.", "שָׂעִיר."] ∧
     (words.drop 64).take 3 = ["אַשְׁכַּח", "תַּנֵּי.", "וְשָׂעִיר."]) ∧
    (animals false = 3 ∧ animals true = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EasternGateAndTheMissingGoat
