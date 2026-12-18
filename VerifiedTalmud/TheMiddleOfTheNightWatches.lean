import VerifiedTalmud.Catalog
/-! 1:1:28. Rebbi’s view is tested against Nathan’s phrase. Model four equal consecutive watches so the end of the second is the start of the third. Mana’s observation about wakefulness leaves watches two through four. The paragraph supplies no ordinal to distinguish the two Mana profiles. -/
namespace Talmud.TheMiddleOfTheNightWatches
open Catalog

def words : List String := ["מַה", "מְקַיֵּים", "רִבִּי", "טַעֲמָא", "דְרִבִּי", "נָתָן", "ראֹשׁ", "הָאַשְׁמוֹרֶת", "הַתִּיכוֹנָה.", "אָמַר", "רִבִּי", "הוּנָא", "סוֹפָהּ", "שֶׁל", "שְׁנִיָּיה", "וְרֹאשָׁהּ", "שֶׁל", "שְׁלִישִׁית", "הֵן", "מְתַוְּוכוֹת", "אֶת", "הַלַּיְלָה.", "אָמַר", "רִבִּי", "מָנָא", "וְיֵאוֹת.", "מִי", "כְתִיב", "תִּיכוֹנוֹת", "לֹא", "תִיכוֹנָה.", "קַדְמִיתָא", "לָא", "מִתְחַשְּׁבָא", "דְּעַד", "כְּדוֹן", "בִּרְיָיתָא", "עֵירִין."]

abbrev endSecond1224 (length : Nat) := 2 * length
abbrev total1224 (length : Nat) := 4 * length
abbrev counted1224 := [2,3,4]

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["רִבִּי"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 4).take 2 = ["דְרִבִּי", "נָתָן"]) else
  if p = «rebbi-huna» then decide ((words.drop 10).take 2 = ["רִבִּי", "הוּנָא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rebbi-huna» = true ∧
     (words.drop 0).take 22 = ["מַה", "מְקַיֵּים", "רִבִּי", "טַעֲמָא", "דְרִבִּי", "נָתָן", "ראֹשׁ", "הָאַשְׁמוֹרֶת", "הַתִּיכוֹנָה.", "אָמַר", "רִבִּי", "הוּנָא", "סוֹפָהּ", "שֶׁל", "שְׁנִיָּיה", "וְרֹאשָׁהּ", "שֶׁל", "שְׁלִישִׁית", "הֵן", "מְתַוְּוכוֹת", "אֶת", "הַלַּיְלָה."]) ∧
    (endSecond1224 n + endSecond1224 n = total1224 n) := by
  refine ⟨by decide, ?_⟩
  unfold endSecond1224 total1224
  omega

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rebbi-huna» = true ∧
     (words.drop 26).take 12 = ["מִי", "כְתִיב", "תִּיכוֹנוֹת", "לֹא", "תִיכוֹנָה.", "קַדְמִיתָא", "לָא", "מִתְחַשְּׁבָא", "דְּעַד", "כְּדוֹן", "בִּרְיָיתָא", "עֵירִין."]) ∧
    (counted1224.length = 3 ∧ counted1224[1]? = some 3 ∧ counted1224[1]? ≠ some 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMiddleOfTheNightWatches
