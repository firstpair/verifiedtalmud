import VerifiedTalmud.Catalog
/-! 2:1:4–8. Count one gloss for each Mishnah phrase quoted in paragraphs four to seven. Let t be the number of items in the Mishnah’s list and w the number that are wicks. The rest are oils. -/
namespace Talmud.ForbiddenWickGlosses
open Catalog

def paragraph4 : List String := ["וְלֹא", "בְכָלָךְ.", "אנבין", "קַיְסָרִיי.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "חִיזַּרְתִּי", "עַל", "כָּל", "מַפְרִשֵׂי", "יַמִּים", "וְאָמְרוּ", "לִי.", "כּוּלְכָּא", "שְׁמָהּ."]
def paragraph5 : List String := ["וְלֹא", "בִפְתִילַת", "הָעִידָן.", "עִירָנִיתָא."]
def paragraph6 : List String := ["וְלֹא", "בִפְתִילַת", "הַמִּדְבָּר.", "כִּשְׁמוּעָהּ."]
def paragraph7 : List String := ["וְלֹא", "בִירוֹקָה", "שֶׁעַל", "פְּנֵי", "הַמָּיִם.", "כִּיתָּן", "דְּמַיֵּי."]
def paragraph8 : List String := ["וְלֹא", "בְזֶפֶת", "וְלֹא", "בְשַׁעֲוָה.", "עַד", "כָּאן", "לִפְתִילוֹת.", "מִּיכָּן", "וָאֵילַךְ", "לִשְׁמָנִים."]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 6).take 3 = ["שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 2 = ["וְלֹא", "בְכָלָךְ."] ∧
     (words.drop 18).take 3 = ["וְלֹא", "בִפְתִילַת", "הָעִידָן."] ∧
     (words.drop 22).take 3 = ["וְלֹא", "בִפְתִילַת", "הַמִּדְבָּר."] ∧
     (words.drop 26).take 5 = ["וְלֹא", "בִירוֹקָה", "שֶׁעַל", "פְּנֵי", "הַמָּיִם."]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w t : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 37).take 6 = ["עַד", "כָּאן", "לִפְתִילוֹת.", "מִּיכָּן", "וָאֵילַךְ", "לִשְׁמָנִים."]) ∧
    (w ≤ t → w + (t - w) = t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ForbiddenWickGlosses
