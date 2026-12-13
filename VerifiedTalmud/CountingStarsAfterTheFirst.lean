import VerifiedTalmud.Catalog
/-! 1:1:6. Rabbi Pinḥas transmits the three-star rule in Rabbi Abba bar Pappa’s name. With the first star excluded, two countable stars require at least three visible ones. Among positive counts below the threshold for certain night, the only counts are one, called day, and two, left in doubt. -/
namespace Talmud.CountingStarsAfterTheFirst
open Catalog

def words : List String := ["כַּמָּה", "כוֹכָבִים", "יֵצְאוּ", "וִיהֵא", "לַיְלָה.", "רִבִּי", "פִינְחָס", "בְּשֵׁם", "רִבִּי", "אַבָּא", "בַּר", "פַּפָּא", "כּוֹכָב", "אֶחָד", "וַדַּאי", "יוֹם.", "שְׁנַיִם", "סָפֵק", "לַיְלָה.", "שְׁלֹשָׁה", "וַדַּאי", "לַיְלָה.", "שְׁנַיִם", "סָפֵק", "וְהָכְתִיב", "עַד", "צֵאת", "הַכּוֹכָבִים.", "אֶלָּא", "מִיעוּט", "כּוֹכָבִים", "שְׁנַיִם.", "קַדְמִיָּא", "לָא", "מִתְחַשֵּׁב."]

def counted (visible : Nat) := visible - 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pinchas» then decide ((words.drop 5).take 2 = ["רִבִּי", "פִינְחָס"]) else
  if p = «rabbi-abba-b-pappa» then decide ((words.drop 8).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "פַּפָּא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-pinchas» = true ∧
     inPassage «rabbi-abba-b-pappa» = true ∧
     (words.drop 29).take 6 = ["מִיעוּט", "כּוֹכָבִים", "שְׁנַיִם.", "קַדְמִיָּא", "לָא", "מִתְחַשֵּׁב."]) ∧
    (2 ≤ counted n ↔ 3 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold counted
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-pinchas» = true ∧
     inPassage «rabbi-abba-b-pappa» = true ∧
     (words.drop 12).take 10 = ["כּוֹכָב", "אֶחָד", "וַדַּאי", "יוֹם.", "שְׁנַיִם", "סָפֵק", "לַיְלָה.", "שְׁלֹשָׁה", "וַדַּאי", "לַיְלָה."]) ∧
    (0 < n → counted n < 2 → (n = 1 ∧ counted n = 0) ∨ (n = 2 ∧ counted n = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold counted
  omega

end Talmud.CountingStarsAfterTheFirst
