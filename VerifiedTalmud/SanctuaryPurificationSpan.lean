import VerifiedTalmud.Catalog
/-! 6:8:7. The passage following the dispute involving Rabbi Shmuel bar Naḥman places the beginning on the first and completion on the sixteenth. Counting both dates gives sixteen days. The proposed one-day removal leaves fifteen dates to explain. Rabbi Idi points to engraved Chaldean images. The calculation does not assign them a separate work schedule. -/
namespace Talmud.SanctuaryPurificationSpan
open Catalog

def words : List String := ["כְּתִיב", "בְּכָל", "לְבָבוֹ", "הֵכִין", "לִדְרוֹשׁ", "הָאֱלֹהִים", "אֵל", "אֲבֹתָיו", "וגו׳.", "רִבִּי", "סִימוֹן", "בַּר", "זַבְדִּי", "וְרִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן.", "חַד", "אָמַר", "אֲפִילוּ", "כַמָּה", "עָשָׂה", "לְטָהֳרַת", "הַקּוֹדֶשׁ", "לֹא", "יָצָא", "יְדֵי", "טָהֳרַת", "הַקּוֹדֶשׁ.", "וְחָרָנָה", "אָמַר.", "אֲפִילוּ", "כָּל", "מַעֲשִׂים", "טוֹבִים", "שֶׁעָשָׂה", "לֹא", "יָצָא", "כְדֵי", "טָהֳרַת", "הַקּוֹדֶשׁ.", "כְּתִיב", "וַיָּחֵילוּ", "בְּאֶחָד", "לַחוֹדֶשׁ", "הָרִאשׁוֹן", "וגו׳.", "וּכְתִיב", "וּבְיוֹם", "שִׁשָּׁה", "עָשָׂר", "לַחוֹדֶשׁ", "הָרִאשׁוֹן", "כִּלּוּ.", "וַהֲלֹא", "לְיוֹם", "אֶחָד", "יְכוֹלִין", "הָיוּ", "לְבָעֵר", "כָּל", "עֲבוֹדָה", "זָרָה", "שֶׁהָיָה", "שָׁם.", "אָמַר", "רִבִּי", "אִידִי.", "מִפְּנֵי", "צַלְמֵי", "כַּשְׂדִים", "שֶׁחֲקוּקִים."]

def occupied (start finish : Nat) := finish + 1 - start

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 13).take 4 = ["וְרִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן."]) else
  false

theorem textualCase (s e : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 42).take 4 = ["וַיָּחֵילוּ", "בְּאֶחָד", "לַחוֹדֶשׁ", "הָרִאשׁוֹן"] ∧
     (words.drop 48).take 6 = ["וּבְיוֹם", "שִׁשָּׁה", "עָשָׂר", "לַחוֹדֶשׁ", "הָרִאשׁוֹן", "כִּלּוּ."]) ∧
    (s = 1 → e = 16 → occupied s e = 16 ∧ e - s = 15) := by
  refine ⟨by decide, ?_⟩
  unfold occupied
  omega

theorem consequence (s e extra : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 54).take 6 = ["וַהֲלֹא", "לְיוֹם", "אֶחָד", "יְכוֹלִין", "הָיוּ", "לְבָעֵר"] ∧
     (words.drop 68).take 4 = ["מִפְּנֵי", "צַלְמֵי", "כַּשְׂדִים", "שֶׁחֲקוּקִים."]) ∧
    (s = 1 → e = 16 → 1 + extra = occupied s e → extra = 15) := by
  refine ⟨by decide, ?_⟩
  unfold occupied
  omega

end Talmud.SanctuaryPurificationSpan
