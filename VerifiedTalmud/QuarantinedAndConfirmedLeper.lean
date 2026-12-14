import VerifiedTalmud.Catalog
/-! 1:8:3. Two persons. The first flag says the Mishnah lists differences of status; the second that it would instead contrast a large and a small white spot, as it would for one person. The supporting argument is Rebbi Ḥanina’s, a name several Sages bear, and he is not modeled. Untended hair and torn clothing are two mourning signs; shaving and the birds are two purification rites. -/
namespace Talmud.QuarantinedAndConfirmedLeper
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוּדָן.", "מַתְנִיתָא", "בִשְׁנֵי", "בְנֵי", "אָדָם.", "אָמַר", "רִבִּי", "חֲנִינָה.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "אֵין", "בֵּין", "מְצוֹרָע", "מוֹסְגָּר", "לִמְצוֹרָע", "מוּחְלָט", "אֶלָּא", "פְּרִיעָה", "וּפְרִימָה", "וְתִגְלַחַת", "וְצִיפֳּרִים.", "הָדָא", "אָמְרָה.", "בִּשְׁנֵי", "בְנֵי", "אָדָם", "אֲנָן", "קַיָימִין.", "אִין", "תֵּימַר.", "בְּאָדָם", "אֶחָד.", "נִיתְנֵי.", "אֵין", "בֵּין", "בַּהֱרֱת", "גְדוֹלָה", "לְבַהֱרֱת", "קְטַנָּה.", "הֵיךְ", "מַה", "דְּאַתְּ", "אֲמַר", "תַּמָּן", "בִּשְׁנֵי", "בְנֵי", "אָדָם", "אֲנָן", "קַיָימִין.", "וְהָכָא", "בִּשְׁנֵי", "בְנֵי", "אָדָם", "אֲנָן", "קַיָימִין."]

abbrev aboutTwoPersons (listsStatusDifferences listsSpotSizes : Bool) := listsStatusDifferences && !listsSpotSizes
abbrev differencesListed (mourningSigns purification : Nat) : Nat := mourningSigns + purification

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "יוּדָן."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 3).take 4 = ["מַתְנִיתָא", "בִשְׁנֵי", "בְנֵי", "אָדָם."]) ∧
    (aboutTwoPersons true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m p : Nat) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 13).take 11 = ["אֵין", "בֵּין", "מְצוֹרָע", "מוֹסְגָּר", "לִמְצוֹרָע", "מוּחְלָט", "אֶלָּא", "פְּרִיעָה", "וּפְרִימָה", "וְתִגְלַחַת", "וְצִיפֳּרִים."]) ∧
    (m = 2 → p = 2 → differencesListed m p = 4) := by
  refine ⟨by decide, ?_⟩
  unfold differencesListed
  omega

end Talmud.QuarantinedAndConfirmedLeper
