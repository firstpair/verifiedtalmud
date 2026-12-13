import VerifiedTalmud.Catalog
/-! 7:1:3. Restricting the conclusion to the speakers in the judicial comparison, rejection of a two-person ruling selects exactly Rabbi Yoḥanan and Reish Lakish. In the reported meal rule, two is the unique group size where invitation is allowed yet optional. At that same number the named judges disagree about validity. -/
namespace Talmud.TwoJudgesAndTheThreeAtTable
open Catalog

def words : List String := ["רִבִּי", "אַבָּא", "בְּשֵׁם", "רַב", "חוּנָא", "רִבִּי", "זְעִירָא", "בְּשֵׁם", "אַבָּא", "בַּר", "יִרְמְיָה", "שְׁלֹשָׁה", "חוֹבָה", "שְׁנַיִם", "רְשׁוּת.", "אָמְרָהּ", "רִבִּי", "זְעִירָא", "קוֹמֵי", "רִבִּי", "יָסָא.", "אָמַר", "לֵיהּ", "אֲנִי", "אֵין", "לִי", "אֶלָּא", "מִשְׁנָה", "שְׁלֹשָׁה", "שֶׁאָכְלוּ", "כְּאַחַת", "חַיָיבִין", "לְזַמֵּן.", "רַבָּנָן", "דְּהָכָא", "כְּדַעְתּוֹן.", "וְרַבָּנָן", "דְּהָתָם", "כְּדַעְתּוֹן.", "שְׁמוּאֵל", "אָמַר", "שְׁנַיִם", "שֶׁדָּנוּ", "דִּינָן", "דִּין", "אֶלָּא", "שֶׁהוּא", "נִקְרָא", "בֵּית", "דִּין", "חָצוּף.", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "תְּרַוֵּיהוֹן", "אָמְרִין", "אֲפִילוּ", "שְׁנַיִם", "שֶׁדָּנוּ", "אֵין", "דִּינָן", "דִּין."]

def invitation (n : Nat) := 2 ≤ n
def obligated (n : Nat) := 3 ≤ n
def validatesTwo (p : Person) := p = «shmuel-(amora)»
def mentioned (p : Person) := p = «shmuel-(amora)» ∨ p = «rabbi-yochanan-b-napacha» ∨ p = «rabbi-shimon-b-lakish»

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 39).take 1 = ["שְׁמוּאֵל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 51).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 53).take 4 = ["וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 39).take 6 = ["שְׁמוּאֵל", "אָמַר", "שְׁנַיִם", "שֶׁדָּנוּ", "דִּינָן", "דִּין"] ∧
     (words.drop 51).take 14 = ["רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "תְּרַוֵּיהוֹן", "אָמְרִין", "אֲפִילוּ", "שְׁנַיִם", "שֶׁדָּנוּ", "אֵין", "דִּינָן", "דִּין."]) ∧
    ((mentioned p ∧ ¬ validatesTwo p) ↔ p = «rabbi-yochanan-b-napacha» ∨ p = «rabbi-shimon-b-lakish») := by
  refine ⟨by decide, ?_⟩
  by_cases h : p = «shmuel-(amora)»
  · subst p
    simp [validatesTwo]
    decide
  · simp [mentioned,validatesTwo,h]

theorem consequence (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 4 = ["שְׁלֹשָׁה", "חוֹבָה", "שְׁנַיִם", "רְשׁוּת."] ∧
     (words.drop 41).take 10 = ["שְׁנַיִם", "שֶׁדָּנוּ", "דִּינָן", "דִּין", "אֶלָּא", "שֶׁהוּא", "נִקְרָא", "בֵּית", "דִּין", "חָצוּף."]) ∧
    ((invitation n ∧ ¬ obligated n) ↔ n = 2 ∧ validatesTwo «shmuel-(amora)» ∧ ¬ validatesTwo «rabbi-yochanan-b-napacha» ∧ ¬ validatesTwo «rabbi-shimon-b-lakish») := by
  refine ⟨by decide, ?_⟩
  have h : validatesTwo «shmuel-(amora)» ∧ ¬ validatesTwo «rabbi-yochanan-b-napacha» ∧ ¬ validatesTwo «rabbi-shimon-b-lakish» := by unfold validatesTwo; decide
  rw [show (n = 2 ∧ validatesTwo «shmuel-(amora)» ∧ ¬ validatesTwo «rabbi-yochanan-b-napacha» ∧ ¬ validatesTwo «rabbi-shimon-b-lakish») ↔ n = 2 from ⟨And.left, fun e => ⟨e,h⟩⟩]
  unfold invitation obligated
  omega

end Talmud.TwoJudgesAndTheThreeAtTable
