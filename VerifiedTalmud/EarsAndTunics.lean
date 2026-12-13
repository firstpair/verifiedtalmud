import VerifiedTalmud.Catalog
/-! 1:1:6. In Rabbi Yose son of Rabbi Bun’s comparison, requiring two tunics rather than one per son of Aaron increases the minimum by exactly the number of sons. Applying the two per-person minima to hearing, the weaker reading includes someone whom the stronger excludes exactly when the number of hearing ears is one. -/
namespace Talmud.EarsAndTunics
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "בָּעֵי.", "חֵרֵשׁ", "בְּאָזְנוֹ", "אַחַת", "מָהוּ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "מַחֲלוֹקֶת", "רִבִּי", "יוֹסֵי", "וְרַבָּנִן.", "דְּתַנֵּי", "וְלִבְנֵי", "אַהֲרֹן", "תַּעֲשֶׂה", "כוּתֳנוֹת.", "רַבָּנִן", "אָמְרֵי.", "שְׁתֵּי", "כוּתֳנוֹת", "לְכָל", "אֶחָד", "וְאֶחָד.", "רִבִּי", "יוֹסֵי", "אָמַר.", "אֲפִילוּ", "כֻתֳּונֶת", "אַחַת", "לָכָל", "אֶחָד", "וְאֶחָד.", "מַה", "טַעֲמוֹן", "דְּרַבָּנִן.", "וְלִבְנֵי", "אַהֲרֹן", "תַּעֲשֶׂה", "כוּתֳנוֹת.", "מַה", "טַעֲמֵיהּ", "דְּרִבִּי", "יוֹסֵי.", "לְמֵאָה", "בְנֵי", "אַהֲרֹן", "תַּעֲשֶׂה", "כוּתֳנוֹת.", "וְהָכָא", "תִּקְרָא", "אֶת", "הַתּוֹרָה", "הַזֹּאת", "נֶגֶד", "כָּל", "יִשְׂרָאֵל", "בְּאָזְנֵיהֶם.", "רַבָּנִן", "אָמְרֵי.", "שְׁתֵּי", "אָזְנַיִים", "לְכָל", "אֶחָד", "וְאֶחָד.", "רִבִּי", "יוֹסֵה", "אוֹמֵר.", "אֲפִילוּ", "אוֹזֶן", "אַחַת", "לָכָל", "אֶחָד", "וְאֶחָד."]

def readings (n : Nat) := (n,2*n)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 8).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 28).take 3 = ["רִבִּי", "יוֹסֵי", "אָמַר."]) else
  if p = «aaron» then decide ((words.drop 18).take 1 = ["אַהֲרֹן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 21).take 7 = ["רַבָּנִן", "אָמְרֵי.", "שְׁתֵּי", "כוּתֳנוֹת", "לְכָל", "אֶחָד", "וְאֶחָד."] ∧
     (words.drop 28).take 9 = ["רִבִּי", "יוֹסֵי", "אָמַר.", "אֲפִילוּ", "כֻתֳּונֶת", "אַחַת", "לָכָל", "אֶחָד", "וְאֶחָד."]) ∧
    ((readings n).2 - (readings n).1 = n) := by
  refine ⟨by decide, ?_⟩
  unfold readings
  omega

theorem consequence (e : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 3).take 4 = ["חֵרֵשׁ", "בְּאָזְנוֹ", "אַחַת", "מָהוּ."] ∧
     (words.drop 62).take 7 = ["רַבָּנִן", "אָמְרֵי.", "שְׁתֵּי", "אָזְנַיִים", "לְכָל", "אֶחָד", "וְאֶחָד."] ∧
     (words.drop 69).take 9 = ["רִבִּי", "יוֹסֵה", "אוֹמֵר.", "אֲפִילוּ", "אוֹזֶן", "אַחַת", "לָכָל", "אֶחָד", "וְאֶחָד."]) ∧
    (((readings 1).1 ≤ e ∧ e < (readings 1).2) ↔ e = 1) := by
  refine ⟨by decide, ?_⟩
  unfold readings
  omega

end Talmud.EarsAndTunics
