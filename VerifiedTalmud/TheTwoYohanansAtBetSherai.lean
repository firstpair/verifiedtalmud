import VerifiedTalmud.Catalog
/-! 8:3:29. Take the four words of the name after “son of”, after “went down” and before “my father”. The first and last names agree in full. The visitor shares the title, given name and “ben”, but the fourth word differs. Index the name in the introduction as Yoḥanan ben Beroka and the name following “went down” as Yoḥanan ben Nuri. Of the two assignments, require the father to agree with the introduction and the visitor to be distinct. This leaves open who pointed out the pool and who drank. In this passage the lookup recognizes only the two complete names. In particular it leaves the common opening undecided, regardless of which occurrence furnished it. -/
namespace Talmud.TheTwoYohanansAtBetSherai
open Catalog

def words : List String := ["תַּנֵּי", "הַמַּיִם", "בְּקַרְקָעוֹת", "אַרְבָּעִים", "סְאָה.", "רִבִּי", "נְחֶמְיָה", "אוֹמֵר", "כְּדֵי", "שֶׁתְּהֵא", "חָבִית", "שִׁיחִין", "מִתְמַלֵּא", "מֵהֶן.", "הַיַּיִן", "בֵּין", "בְּכֵלִים", "בֵּין", "בְּקַרְקָעוֹת", "כָּל", "שֶׁהוּא.", "הַיַּיִן", "כָּל", "זְמָן", "שֶׁהוּא", "תוֹסֵס", "אֵין", "בוֹ", "מִשּׁוּם", "גִּילּוּי.", "כַּמָּה", "תוֹסֵס", "עַד", "שְלֹשָׁה", "יָמִים.", "וּמַעֲשֶׂה", "שֶׁנִּמְצָא", "נָחָשׁ", "בְּצַד", "הַבּוֹר", "שֶׁל", "יַיִן.", "וּבָא", "מַעֲשֶׂה", "לִפְנֵי", "רִבִּי", "יוּדָה", "וְהִתִּיר.", "מַעֲיָין", "כָּל", "זְמָן", "שֶׁהוּא", "מוֹשֵׁךְ", "אֵין", "בּוֹ", "מִשּׁוּם", "גִּילּוּי.", "אָמַר", "רִבִּי", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָא", "מַעֲשֶׂה", "שֶׁיָּרַד", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי", "אֶצֶל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָא", "אַבָּא", "לְבֵית", "שֵׂרִיי.", "וְהַרְאֵהוּ", "גּוֹבִי", "שֶׁלֹּא", "הָיָה", "בוֹ", "אֶלָּא", "שְׁלֹשֶׁת", "לוֹגִין", "מַיִם", "וְהָיוּ", "הַגְּשָׁמִים", "מְטַפְטְפִין", "וְיוֹרְדִין", "וְשָׁחָה", "וְשָׁתָה.", "וְאָמַר", "כָּזֶה", "אֶין", "בּוֹ", "מִשּׁוּם", "גִּילּוּי."]


def fourAt (n : Nat) := (words.drop n).take 4
def introduction := fourAt 62
def visitor := fourAt 68
def father := fourAt 73
def reading (swap : Bool) :=
  if swap then (visitor,father) else (father,visitor)
def nameAt (s : List String) : Option Person :=
  if s = introduction then some «rabbi-yohanan-b-berokah»
  else if s = visitor then some «rabbi-yohanan-b-nuri»
  else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 57).take 3 = ["אָמַר", "רִבִּי", "יִשְׁמָעֵאל"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 60).take 6 = ["בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָא"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 67).take 5 = ["שֶׁיָּרַד", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי"]) else
  false

theorem whichWordDiffers :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 57).take 9 = ["אָמַר", "רִבִּי", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָא"] ∧
     (words.drop 66).take 14 = ["מַעֲשֶׂה", "שֶׁיָּרַד", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי", "אֶצֶל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָא", "אַבָּא", "לְבֵית", "שֵׂרִיי."]) ∧
    (introduction = father ∧ father.take 3 = visitor.take 3 ∧ father[3]? ≠ visitor[3]? ∧ father.length = 4 ∧ visitor.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem fatherAndVisitor (swap : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 58).take 8 = ["רִבִּי", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָא"] ∧
     (words.drop 67).take 11 = ["שֶׁיָּרַד", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי", "אֶצֶל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָא", "אַבָּא"]) ∧
    (((reading swap).1 = introduction ∧ (reading swap).2 ≠ introduction ↔ swap = false) ∧ (nameAt (reading swap).1 = some «rabbi-yohanan-b-berokah» ∧ nameAt (reading swap).2 = some «rabbi-yohanan-b-nuri» ↔ swap = false)) := by
  refine ⟨by decide, ?_⟩
  cases swap <;> decide

theorem unidentifiedWords (s : List String) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 68).take 10 = ["רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי", "אֶצֶל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָא", "אַבָּא"]) ∧
    ((nameAt s ≠ none ↔ s = father ∨ s = visitor) ∧ nameAt (father.take 3) = none ∧ nameAt (visitor.take 3) = none) := by
  refine ⟨by decide, ?_⟩
  refine ⟨?_, by decide⟩
  have same : introduction = father := by decide
  unfold nameAt
  rw [same]
  have ne : visitor ≠ father := by decide
  by_cases h : s = father <;> by_cases k : s = visitor <;> simp [h, k, ne]

end Talmud.TheTwoYohanansAtBetSherai
